# Deferred Hard Preemption Architecture

This document describes why deferred hard preemption exists in this experimental Rust toolchain fork and how the language, standard library, MIR analysis, LLVM backend, and runtime boundary fit together.

## 1. Motivation and Threat Model

Rust and `async`/`await` assume cooperative scheduling where tasks yield only at explicit `.await` points. Hard-preempting an arbitrary task on a worker thread (via POSIX signals or Windows thread suspension) allows an async runtime to bound tail latency against CPU-bound loops and non-yielding futures, while preserving `!Send` task pinning on the creating OS worker thread.

Multiplexing logical tasks on the same OS thread creates four concrete soundness and liveness hazards.

1. **Same-thread reentrant aliasing of thread-local state** — `#[thread_local]` statics, `thread_local!` (`LocalKey`), and OS TLS keys are shared by every task multiplexed on the same OS thread. Suspending a task while it holds a live borrow, raw pointer, `Cell`/`RefCell` access, or TLS-cloned `Rc` exposes interior-mutable state to reentrant aliasing or torn non-atomic writes from a sibling task.
2. **Same-thread lock deadlock and thread-identity aliasing** — Suspending while holding a non-reentrant lock (`std::sync::Mutex`, `RwLock`, `parking_lot`, `spin`, `once_cell`, `foldhash`, allocator locks, `libunwind` locks) deadlocks sibling tasks on the same OS thread. For locks or pools keyed by `ThreadId` (`ReentrantLock`, `regex-automata::Pool`), another task on the same OS thread observes the same `ThreadId` and can violate exclusive ownership.
3. **Foreign, unwind, and low-level runtime invariants** — C FFI, inline assembly, `#[unsafe(naked)]`, `compiler_builtins`, panic unwinding (`LOCAL_PANIC_COUNT`, `libunwind`), and custom stack switches assume uninterrupted OS-thread execution.
4. **Machine-level asynchronous signal safety** — An asynchronous OS signal or `SuspendThread` capture can interrupt arbitrary machine instructions unless the runtime restricts asynchronous capture strictly to compiler-verified safepoint PCs and saves full architectural register state.

**Deferred hard preemption** solves all four hazards by trading preemption latency inside short critical sections for soundness. Compiler analysis proves which functions and basic blocks are safe to preempt, automatically brackets hazardous operations with balanced deferral guards (`DEFER_STATE`), and emits fail-closed safepoint allowlists. Pure compute code runs at deferral depth `0` with zero guard overhead, while hazardous sections defer preemption until their outermost guard exits.

### Core Invariants

- **Zero-diff off mode** — Under `-Zpreempt-mode=off` (the default), LLVM IR, machine code, metadata tables, exported symbols in `libstd`, compile-time queries, and runtime performance match upstream. Every preemption static, hook, and C ABI export in `core`, `alloc`, `std`, `panic_unwind`, and `test` is gated behind `#[cfg(preempt_compiler)]`.
- **Idiomatic Rust works unmodified** — Normal Rust programs and unmodified crates.io synchronization/TLS libraries (`parking_lot`, `lock_api`, `once_cell`, `spin`, `crossbeam-epoch`, `foldhash`, `rand`, `regex`) compile and run soundly without special coding styles or crate forks.
- **Fail-closed by construction** — Missing metadata, opaque FFI, inline assembly, indirect calls with post-call obligations, and uncertain LLVM optimizations degrade conservatively to deferred execution or synchronous polling.
- **Incremental fingerprint stability** — Every query and summary representation is deterministically hashed and verified under `-Z incremental-verify-ich`.

## 2. Compiler Flags and Modes

| Flag | Values | Purpose |
| --- | --- | --- |
| `-Z preempt-mode=<mode>` | `off` (default), `sync`, `async`, `on` (alias for `async`), `hybrid` | Controls MIR analysis, lowering, and safepoint emission |
| `-Z preempt-poll-budget=<N>` | `0` (default) or stride `N` | Iteration stride for compiler-inserted synchronous loop backedge polls (`0` checks every eligible backedge) |
| `-Z preempt-diagnostics=<level>` | `none` (default), `summary`, `detailed` | Emits per-function preemption classification diagnostics |
| `-Z preempt-emit-causes=<bool>` | `no` (default), `yes` | Emits `.preempt_causes` / `__DATA,__preempt_cs` / `.preemptc` runtime deferral-cause site tables |
| `-Z preempt-summary-report=<path>` | optional file path | Appends per-function analysis summaries as JSONL |

Mode behavior differs strictly in how preemptible code yields.

- **`sync`** — Emits deferral guards around hazardous regions and synchronous `compiler_poll_point` checks on safe loop backedges. Requires no OS signal handler.
- **`async` (`on`)** — Emits deferral guards around hazardous regions and fail-closed safepoint allowlist sections (`__TEXT,__preempt_safe`, `.text.preempt_safe` + `.preempt_safepoints`, `.psafe`) for asynchronous OS preemption.
- **`hybrid`** — Emits asynchronous safepoint allowlist sections for pure `Preemptible` functions and falls back to synchronous loop backedge polls inside mixed functions that contain both safe loops and deferred operations.

Whenever `-Z preempt-mode` is enabled, `compiler/rustc_session/src/config/cfg.rs` automatically defines `cfg(preempt_compiler)` and `cfg(preempt_mode = "...")` while explicitly rejecting forged `--cfg preempt_compiler` flags on the command line.

## 3. Pipeline Overview

```mermaid
flowchart TD
    A["Layer 1: Language & Type System<br/>PreemptGuardFree, PreemptValue<br/>3 internal attrs + preempt_uninstrumented"] --> B["Layer 2: Standard Library<br/>cfg(preempt_compiler) OS/TLS/lock roots<br/>DEFER_STATE, POISON_BIT, TaskDeferDomain"]
    B --> C["Layer 3A: Monomorphized Call Graph<br/>preempt_direct_callees, preempt_def_attrs<br/>preempt_codegen_summaries (O(N+E) Tarjan SCC)"]
    C --> D["Layer 3B: Concrete MIR Analysis<br/>domains.rs, sync_locks.rs, compose.rs, analysis.rs<br/>PointerOrigin, guard ownership, lock sections"]
    D --> E["Layer 3C: MIR Lowering & Verification<br/>lower.rs (region coalescing, static active, polls)<br/>verify.rs (depth balance, unwind, cleanup checks)"]
    E --> F["Layer 4A: LLVM Codegen & PassWrapper<br/>Single inner barriers, PreemptIndirect shims<br/>PreemptSafePointSanitizePass (ELF/Mach-O/PE)"]
    F --> G["Layer 4B: Runtime ABI<br/>7 __rust_preempt_* C symbols<br/>Fail-closed PC allowlist + TaskDeferDomain"]
```

## 4. Layer 1 — Language and Type System

### Auto Traits (`library/core/src/marker.rs`, `compiler/rustc_ty_utils/src/common_traits.rs`)

Two compiler-internal `#[lang]` auto traits propagate structurally through ADTs, tuples, closures, and async coroutines via `rustc`'s canonical trait solver.

- **`core::marker::PreemptGuardFree`** — Implemented automatically for every type whose fields contain no live preemption guard. Negative impls apply strictly to explicit guard and thread-identity roots (`DeferGuard`, `YieldGuard`, `std::sync` mutex/rwlock/reentrant-lock guards, and `std::thread::ThreadId`). `PhantomData<T>`, `*const T`, and `*mut T` implement `PreemptGuardFree` unconditionally so `Pin<Box<dyn Future>>` and other boxed trait objects remain preemptible unless concrete provenance analysis proves they hold a guard.
- **`core::marker::PreemptValue`** — Represents values free of raw pointers and unguarded `UnsafeCell`/`UnsafePinned` interior mutability. Negative impls apply to `*const T`, `*mut T`, `NonNull` pattern pointers, `UnsafeCell<T>`, and `UnsafePinned<T>`. Explicit positive impls cover safe heap/sync containers whose owned contents are `PreemptValue` (such as `Box<T, Global>`).

In `compiler/rustc_middle/src/ty/util.rs`, `Ty::is_preempt_guard_free` and `Ty::is_preempt_value` fast-path primitives, raw pointers, and trivial references, and run `tcx.erase_and_anonymize_regions(self)` before calling the cached `is_preempt_guard_free_raw` / `is_preempt_value_raw` queries so locals with distinct lifetime variables share one trait-solver cache entry.

### Closed Attribute Set (`compiler/rustc_attr_ir`, `compiler/rustc_attr_parsing`)

- **`#[rustc_preempt_root(tls | thread_id | sync_wait)]`** — Marks irreducible standard-library primitive roots (TLS key access, thread identity queries, OS parking/futex/condvar waits).
- **`#[rustc_preempt_runtime]`** — Marks internal preemption runtime modules (`core::sync::preempt`, `std::sync::preempt`, `std::sys::preempt`) excluded from self-instrumentation.
- **`#[rustc_preempt_boundary]`** — Marks OS thread entry points (`thread_start`, `rt::lang_start`, `catch_unwind` boundaries) and test-runner boundaries.
- **`#[preempt_uninstrumented]` and `#[preempt_uninstrumented(trampoline)]`** — Unstable feature-gated attribute (`#![feature(preempt_uninstrumented)]`) for runtime authors. The plain form marks async-signal-safe signal handlers and assembly trampolines (`RequiresCallerDeferral`, uninstrumented). The `trampoline` form marks runtime task/TLS boundary functions (such as `preempt::defer::poll_future` and scoped TLS wrappers) so they are excluded from `PreemptIndirect` wrapping while still composing their callback closure's `ReturnObligation` (`Poison`, `TiedToReturn`, or `TiedToArgs`) back to callers.

## 5. Layer 2 — Standard Library Roots and Runtime State

Every preemption static and hook in `library/{core,alloc,std,panic_unwind,test}` is wrapped in `#[cfg(preempt_compiler)]`.

### `DEFER_STATE` and Poison Latching (`library/core/src/sync/preempt.rs`)

Each OS thread owns a thread-local `DEFER_STATE` holding a packed atomic `depth: AtomicUsize` (low 63 bits store the saturating nesting count, top bit `POISON_BIT` latches indefinite poll-scoped deferral), a `pending: AtomicBool` flag set by the OS runtime when a preemption signal arrives while deferred, a `send_state` pointer for cross-thread `Send` deferral tokens, and `LAST_CAUSE` for optional cause attribution.

- **Task poll isolation (`TaskDeferDomain`)** — `DeferState` stores compiler depth and explicit depth plus the hard-poll-active flag in `explicit_state`. `enter_task_domain()` saves the outer compiler depth, executes the task poll, and restores the outer state on exit. `try_enter_task_domain()` does this only inside an active hard-poll window and when explicit deferral depth is zero, and it preserves poison from both the saved and returned task state. `HardPollGuard` restores the previous hard-poll flag on normal return or unwind.
- **Out-of-line compiler helpers** — Under `cfg(preempt_compiler)`, `compiler_enter_fast`, `compiler_enter`, `compiler_exit`, `compiler_poison`, and `compiler_poll_point` carry `#[inline(never)]` and are exported directly from `libcore`. The fast entry helper updates the current thread's `DEFER_STATE` depth with `Ordering::Relaxed`. Cause recording at `d == 0` uses a `#[cold] #[inline(never)]` helper. Under `not(preempt_compiler)`, they compile to `#[inline(always)]` no-ops.

## 6. Layer 3 — Concrete MIR Pipeline

Analysis and lowering run strictly on **post-monomorphization concrete MIR**, avoiding polymorphic MIR clones and eliminating false positives on generic wrappers like `Option::map`, `Vec`, `Arc`, and `Mutex` when instantiated with preemptible types.

### Module Map (`compiler/rustc_mir_transform/src/preempt/`)

| File | Responsibility |
| --- | --- |
| `mod.rs` | Registers query providers (`preempt_export_summary`, `preempt_mono_summary`, `preempt_direct_callees`, `preempt_ty_is_send`, `preempt_def_attrs`, `preempt_codegen_summaries`, `preempt_instrumented_mir`) |
| `domains.rs` | Root-Driven Provenance abstract domains (`PointerOrigin`, `AbstractState`), local type fact precomputation, cached `compute_preempt_ty_is_send`, raw-pointer/closure/dyn ownership helpers, and ZST constant-guard tracking |
| `compose.rs` | Pure summary algebra (`merge_return_obligation`, `compose_direct_call`, `compose_callback_into_boundary`, `boundary_callback_arg_mask`) and unit tests |
| `sync_locks.rs` | Atomic RMW and constant-`Ordering` recognition across O0/O2, sync-guard return detection, and acquire-to-release critical-section region computation |
| `solver.rs` | Cached direct-callee extraction (`preempt_direct_callees`), single-instance `preempt_mono_summary`, and crate-wide `O(N + E)` Tarjan SCC batch solver (`preempt_codegen_summaries`) with single-iteration solving for acyclic singleton SCCs and zero-copy borrowed MIR for non-generic items |
| `analysis.rs` | Intra-procedural fixed-point dataflow (`analyze_body_with_summaries`), provenance and guard tracking, drop-suppression poisoning (`ManuallyDrop`, `union`, `mem::forget`), and `u64`-accelerated `mark_live_obligations` |
| `lower.rs` | Zero-clone fast path for loop-free `Preemptible` functions, safe bridge-block coalescing, static `active`-flag elimination, balanced `enter`/`exit`/`poison`/`poll` MIR emission, and incremental `split_before_safe_call` |
| `verify.rs` | Post-lowering MIR verifier (`verify_post_opt`) asserting depth balance on all returns and unwinds, zero polls in cleanup or deferred blocks, and deferral around all FFI and inline assembly |
| `diagnostics.rs` | Emits `-Z preempt-diagnostics` notes and `-Z preempt-summary-report` JSONL records |

### Summary Lattice (`compiler/rustc_middle/src/middle/preempt.rs`)

Every monomorphized `Instance` reduces to a compact `PreemptSummary` with three core fields.

- **`BodyEffect`** — `Preemptible` (entire body safe for `__preempt_safe`), `SelfContainedDeferred` (body brackets its own hazardous blocks and returns at entry depth), or `RequiresCallerDeferral` (opaque FFI, naked fn, `#[preempt_uninstrumented]`, or missing metadata requiring caller-side deferral). Root-Driven Provenance starts Rust-ABI raw pointer arguments as `SafePrivate` and extern ABI raw pointer arguments as `UnknownRaw`.
- **`ReturnObligation`** — `None`, `TiedToArgs(u64)` (writes a guard or TLS handle into caller-supplied `&mut`/closure upvar arguments), `TiedToReturn` (returns a guard or TLS-derived handle whose lifetime defers the caller), or `Poison` (indefinite poll-scoped deferral via `mem::forget`, drop suppression of a guard, or TLS-to-global / pointer-to-integer escape).
- **`self_emits_poison`** — Distinguishes self-instrumented callees that already emit `preempt_defer_poison()` dynamically on their originating cold branch (so callers do not eagerly defer or pre-poison hot paths like `stacker::maybe_grow`) from uninstrumented or foreign callees that require caller-side poisoning.

### Handling Unmodified Third-Party Crates

Concrete MIR inference handles unmodified crates directly from primitive operations.

- **Locks and once primitives (`parking_lot`, `lock_api`, `spin`, `once_cell`)** — `sync_locks.rs` identifies atomic acquire RMW/CAS loops and `PreemptRootKind::SyncWait` operations, tracks acquire-to-release critical sections inside self-contained lock bodies, and marks `!PreemptValue + needs_drop` guard return types as `TiedToReturn` so callers stay deferred across the guard's live range.
- **Root-Driven Provenance** — `PointerOrigin` (`SafePrivate < UnknownRaw < Tls`) propagates from TLS, global mutable state, and FFI roots through pointer and cell lifetimes. Rust-ABI raw pointer arguments begin as `SafePrivate` because Rust callers defer around those roots. Bare raw pointers at extern ABI entry points begin as `UnknownRaw`.
- **Effect-Based Intrinsic Classification** — Pure `#[rustc_intrinsic]` instances and pure register `LlvmIntrinsic` operations retain their effects as preemptible. Intrinsics with memory, synchronization, or other hazardous effects remain deferred.
- **Thread-local caches and epoch reclamation (`foldhash`, `rand`, `crossbeam-epoch`, `regex`)** — Provenance tracks TLS roots and thread-identity comparisons (`ThreadId`), deferring across TLS-derived pointer and cell lifetimes. Task-private `Cell`/`RefCell`/`Rc` and private slice/iterator kernels remain at depth `0`.
- **Raw-pointer writes and drop suppression** — `analysis.rs` tracks `mut_ref_target` aliases across mutable raw pointer copies/casts (covering `Box::new`'s `write_via_move` lowering) and ZST guards folded into `Operand::Constant` by MIR `ConstProp`. `ManuallyDrop` and `mem::forget` poison when suppressing drop on a `needs_drop` guard-bearing value or when given a `PointerOrigin::Tls` handle, while letting `!needs_drop` borrows like `MaybeUninit::new(&mut dyn FnMut())` in `psm::on_stack` stay unpoisoned.
- **Indirect calls (`PreemptIndirect` shims)** — `wrap_indirect_preempt_instance` in `compiler/rustc_middle/src/middle/preempt.rs` and `compiler/rustc_monomorphize/src/collector.rs` wraps function pointers, vtable methods, and reified closures that require caller deferral or return untracked obligations in a compiler-generated shim so indirect callers stay sound without knowing the callee statically.

### Compile-Time Performance Design

Preemption instrumentation is structured to stay within ~1.1×–1.4× of `-Zpreempt-mode=off` compile time even on large async crates like `tokio`.

- **Single crate-wide `O(N + E)` SCC pass (`preempt_codegen_summaries`)** — Seeds one `Solver` from `collect_and_partition_mono_items`, solving every reachable monomorphized instance once (with 1-iteration solving on non-recursive singleton SCCs) and serving `lower.rs`, `analysis.rs`, `rustc_codegen_ssa`, and `rustc_metadata` via `O(log N)` binary search (`lookup_codegen_summary`).
- **Cached per-item queries** — `preempt_direct_callees` inspects only MIR terminators without cloning bodies, `preempt_def_attrs` caches all five preemption attributes into one `usize` per `DefId`, and `preempt_ty_is_send` caches erased-region `Send` checks.
- **Region coalescing and compact IR** — `lower.rs` absorbs non-loop, non-call bridge blocks between deferred blocks, omits `active: bool` state whenever cleanup roots have uniform deferral state, and skips cloning/analyzing loop-free `Preemptible` functions. Out-of-line `compiler_{enter,exit,poison,poll_point}` helpers and single inner barriers keep PreLink and ThinLTO bitcode compact.
- **Caller-scoped MIR inlining gate (`compiler/rustc_mir_transform/src/inline.rs`)** — Blocks MIR inlining of callees with direct hazards (FFI, `InlineAsm`, `PreemptRootKind`) only into hazard-free callers, preserving `__preempt_safe` placement for callers like `stacker::maybe_grow` without inflating function counts in already-deferred callers.
- **Reachability-filtered `.rmeta` exports (`compiler/rustc_metadata/src/rmeta/encoder.rs`)** — Encodes `preempt_export_summary` only for items reachable by downstream crates (`reachable_set`).
- **Incremental schema versioning (`compiler/rustc_incremental/src/persist/file_format.rs`)** — Appends `/preempt-v{PREEMPT_SUMMARY_SCHEMA_VERSION}` (currently `v11`) to `dep-graph.bin` headers when `-Zpreempt-mode` is enabled so query or summary schema updates auto-invalidate stale caches cleanly.
- Lifetime-generic `.rmeta` summaries are exported; `stores_arg_to_upvar` is tracked separately from `unknown_raw_args_mask`, and lock-guard returns require an unreleased acquire reaching a return.

## 7. Layer 4 — LLVM Safepoints and Runtime ABI

### Codegen Barriers and `PreemptSafePointSanitizePass`

- `compiler/rustc_codegen_ssa/src/mir/intrinsic.rs` lowers `preempt_defer_enter`, `preempt_defer_exit`, and `preempt_defer_poison` to a call to the corresponding `core::sync::preempt::compiler_*` helper plus one inner `preempt_compiler_barrier` (`fence syncscope("singlethread") seq_cst` and `asm sideeffect "", "~{memory}"` tagged with `!rust.preempt.marker`).
- `compiler/rustc_codegen_ssa/src/mir/mod.rs` attaches `"rust-preempt-safe"` to functions whose summary is `BodyEffect::Preemptible` (excluding runtime internals and boundaries). A proven TLS-only `is_section_protected_leaf` remains outside `__preempt_safe` and skips compiler deferral hooks.
- `compiler/rustc_llvm/llvm-wrapper/PassWrapper.cpp` prevents unsafe cross-boundary inlining before optimization (memoizing `hasLoopOrNonIntrinsicCall` per module), verifies via `isPreemptSafeInstructions` that every `"rust-preempt-safe"` function remains free of markers, atomic RMW/cmpxchg, fences, volatile accesses, >64-bit atomics, non-empty inline assembly, catch pads, and preemption helper calls, strips markers on the final stage, preserves analyses when a function is unmodified, and places verified functions into the platform allowlist section. It forces inline calls from section-protected leaves to eligible defined loop-free safe callees, and recursively inlines eligible safe wrappers into deferred callers while leaving noinline and loop-containing safe callees out of line.

| Target Object Format | Allowlist Text Section | Per-Instruction Metadata |
| --- | --- | --- |
| Mach-O (macOS / Apple Silicon) | `__TEXT,__preempt_safe,regular,pure_instructions` | Section bounds discovered via `dyld` / Mach-O headers |
| ELF (Linux / FreeBSD) | `.text.preempt_safe` | `!pcsections !{!".preempt_safepoints"}` emitted on every eligible instruction |
| PE / COFF (Windows) | `.psafe` | Section bounds discovered via PE image headers |

### Runtime C ABI (`library/std/src/sys/preempt.rs`)

When compiled with `cfg(preempt_compiler)`, `libstd` exports seven `extern "C"` hooks for the preemption runtime (`../preempt`) and low-level platform adapters.

- `__rust_preempt_defer_enter` / `__rust_preempt_defer_exit` / `__rust_preempt_defer_exit_slow`
- `__rust_preempt_defer_enter_send` / `__rust_preempt_defer_exit_send`
- `__rust_preempt_poll_point`
- `__rust_preempt_defer_is_pending`

## 8. Build, Verification, and Upstream Sync

### Building and Syncing `preempt-std`

```bash
# Full stage-1 hybrid toolchain build (compiler, hybrid libstd, rustdoc, clippy)
./x build compiler library rustdoc clippy --stage 1 --set rust.preempt-mode=hybrid

# Sync stage-1 into build/preempt-std-toolchain (linked as `preempt-std` in rustup)
.preempt-plan/harness/sync_preempt_std.sh

# Clean all stage-1 build directories while preserving stage0 and ci-llvm
./x clean --stage 0
```

### Verification Gates

```bash
# Tier 0 — compiler unit tests (domains, compose, sync_locks)
./x test compiler/rustc_mir_transform --test-args preempt::

# Tier 1 — UI, codegen-llvm, run-make, and incremental ICH verification
./x test tests/ui/preempt tests/ui/check-cfg/well-known-names.rs \
  tests/codegen-llvm/preempt tests/run-make/preempt-* \
  --stage 1 --keep-stage 1 --keep-stage-std 1 --set rust.preempt-mode=hybrid --force-rerun
.preempt-plan/harness/check_verify_ich.sh

# Tier 2 — adversarial O0/O2 preemption invariant runner
.preempt-plan/torture/run.sh

# Tier 3A — off-mode zero-diff parity (rebuild hybrid + re-sync afterward)
./x build library --stage 1 && .preempt-plan/harness/check_off_mode_parity.sh

# Compile-time and IR-size benchmark against tokio --lib
.preempt-plan/harness/bench_compile_time.sh
```

### Syncing with Upstream `rust-lang/rust`

Keep all preemption work as a clean commit on top of `upstream/main` so future syncs avoid replaying legacy history. After rebasing or merging `upstream/main`, audit `git diff <old-base>..upstream/main` across `library/std/src/sync`, `library/std/src/sys/sync`, `library/std/src/sys/thread_local`, `library/std/src/thread`, and `compiler/rustc_middle/src/mir/syntax.rs` for new guard types, OS synchronization/TLS roots, or MIR variants, bump `PREEMPT_SUMMARY_SCHEMA_VERSION` if query schemas change, run `./x clean` when `stage0` or `ci-llvm` bumps, and re-run all verification gates above.

## 9. Documented Exceptions and Tradeoffs

- **Segmented stacks (`stacker`)** — `stacker` caches the native OS stack bottom per thread, so detached task stacks require `stacker::replace_stack_limit` synchronization via `preempt/stacker` (and a private `#[cfg(preempt_compiler)]` Win32 fiber guard in `stacker`'s Windows backend). `stacker::maybe_grow`'s fast path runs at depth `0` inside `__preempt_safe`, while `stacker::grow` defers automatically across `psm::on_stack`.
- **Async runtime task-scoped TLS (`tokio`)** — Multiplexing tasks on a shared OS thread requires saving and restoring runtime context and `task_local!` slots across hard suspension via `preempt`'s `ScopeStack` and `defer::poll_future`.
- **Out-of-line compiler helpers** — Marking `compiler_{enter,exit,poison,poll_point}` `#[inline(never)]` under `cfg(preempt_compiler)` keeps release ThinLTO compile times ~25× faster and shrinks IR/L1i footprint at the cost of a direct call (~1–3 ns) at deferred transitions and mixed-function backedges. Pure preemptible loops in `__preempt_safe` incur zero calls.
- **Conservative deferral zones** — Foreign FFI calls, inline assembly, `#[unsafe(naked)]` functions, `#[preempt_uninstrumented]` code, and panic unwinding execute deferred until returning to preemptible Rust code.
