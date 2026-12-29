# Deferred Hard Preemption Architecture

This document records the deferred hard preemption architecture at summary schema v19 in this experimental Rust toolchain fork. It covers the canonical type queries, monomorphized MIR summaries and analysis, LLVM safepoint handling, safe-loop outlining, and runtime deferral state.

The formal 25-invariant soundness and liveness catalog (including the exhaustive 140-variant compiler enum coverage tables across 14 enums, the 22-row safety and liveness duality table, and documented soundness boundaries) lives alongside this file in [INVARIANTS.md](INVARIANTS.md), and the tracked executable combinatorial matrix lives in `tests/run-make/preempt-invariant-matrix/`.

## 1. Design Overview

Hard-preempting an async task on a worker thread can bound latency during CPU-bound work. Tasks that share an OS thread also share thread-local state, lock ownership, thread identity, and low-level runtime state. A preemption boundary therefore needs compiler analysis that identifies safe execution points and defers preemption across operations that depend on uninterrupted thread execution.

The compiler analyzes concrete MIR after monomorphization. It computes summaries for functions and composes them across direct and indirect calls. MIR lowering inserts balanced deferral operations around hazardous regions and polls on eligible loop backedges. LLVM validates safe functions and emits platform safepoint metadata. The runtime keeps the current deferral state per OS thread and exposes task-domain operations to the scheduler.

The analysis fails closed when metadata or effects are uncertain. It classifies TLS and thread-identity roots, synchronization behavior, raw-pointer provenance, foreign calls, inline assembly, and opaque indirect calls. Runtime and boundary functions receive explicit roles in the same summary model.

## 2. Canonical Type Queries

`compiler/rustc_ty_utils/src/common_traits.rs` provides the cached `is_send_raw` and `preempt_ty_props` queries. `preempt_ty_props` returns the compact `PreemptTyProps` bitflags defined in `compiler/rustc_middle/src/middle/preempt.rs`. The flags summarize facts used by preemption analysis, including owned dynamic objects, pointer or reference containment, function pointers, refcount wrappers, and non-`Send` shared references.

`Ty::is_preempt_send` in `compiler/rustc_middle/src/ty/util.rs` performs the canonical preemption-specific `Send` check. It handles trivial types directly, rejects raw pointers, and uses the cached trait query for other types after erasing and anonymizing regions. `Ty::preempt_ty_props` also erases and anonymizes regions before using the cached property query. These queries centralize type facts consumed by MIR analysis.

## 3. Summary Schema v19

`PREEMPT_SUMMARY_SCHEMA_VERSION` is `19`. The version covers changes to summary layout, generalized static `SectionLeaf` classification, MIR-driven trampoline callback resolution (including nested trampoline closure attribute inheritance and upvar escape propagation), coroutine-isolated `SyncTarget` and promoted-guard `Drop` pairing, projected out-parameter and `CoroutineClosure` tracking, compound constant allocation scanning, exhaustive `InstanceKind` / `ShimKind` indirect wrapping, `TailCall` obligation transfer, `unnamed_addr` linker ICF isolation, compositional relational `arg_to_arg_matrix` flow, unwind-free `ManuallyDrop` guard ownership transfer, exhaustive `TyKind` structural walks, LLVM `MemIntrinsic` / `IndirectBr` rejection, and preemption analysis semantics that affect incremental state.

`PreemptSummary` is an orthogonal product lattice. Its fields represent independent dimensions, and `PreemptSummary::join` combines them component by component.

| Field | Meaning |
| --- | --- |
| `role: FnRole` | `Normal`, `SectionLeaf`, `BoundaryTrampoline`, or `RuntimeInternal` |
| `body_effect: BodyEffect` | `Preemptible`, `SelfContainedDeferred`, or `RequiresCallerDeferral` |
| `flags: SummaryFlags` | Independent facts about returns, poisoning, synchronization, argument addresses, and loops or opaque calls |
| `guard_args_mask` | Arguments that may carry a preemption guard obligation |
| `tls_args_mask` | Arguments that may carry a TLS-derived obligation |
| `unknown_raw_args_mask` | Arguments with unresolved raw-pointer provenance |
| `arg_to_ret_mask` | Arguments that can flow into the return value |
| `arg_to_arg_matrix` | 8x8 bit-matrix of arguments that can flow into mutable carrier arguments |
| `diagnostic_cause` | Opaque diagnostic-only cause label |

`FnRole` and `BodyEffect` join by their ordered severity. `SummaryFlags` and argument masks join by bitwise union. `DiagnosticCause` merges deterministically and remains separate from soundness decisions. The flags include `HAS_UNACQUIRED_RELEASE` for behavioral release evidence and `HAS_LOOP_OR_OPAQUE_CALL` for LLVM safe-leaf selection.

`PreemptSummary::indirect_shim_decision` is the unified policy for indirect-call shims. It derives `None`, `DeferOnly`, or `Poison` from the callee role, effect, flags, and argument masks. `RETURNS_UNKNOWN_RAW` remains a caller-side decision at the indirect call site.

## 4. Modular MIR Analysis

The modules under `compiler/rustc_mir_transform/src/preempt/` divide call-graph summaries, intraprocedural analysis, and MIR instrumentation into focused components.

| Module | Responsibility |
| --- | --- |
| `mod.rs` | Registers providers for exported and monomorphized summaries, direct callees, definition attributes, crate-wide summaries, and instrumented MIR |
| `intrinsics.rs` | Single-source classification for atomic operations, ordering, Rust intrinsics, and pure LLVM intrinsics |
| `domains.rs` | `AbstractState`, the `SafePrivate` / `UnknownRaw` / `Tls` `PointerOrigin` domain, cached local type facts, and `SmallLocalSet` |
| `compose.rs` | Product-summary composition for direct calls, callback boundaries, and return obligations |
| `sync_locks.rs` | Acquire and release pairing, critical-section regions, and four-field `SyncTarget` chains rooted at an argument, local, or static |
| `provenance.rs` | O(N) fast-path pre-scan plus sparse reverse-postorder flow-sensitive provenance analysis and top-level field masks |
| `obligations.rs` | Liveness and propagation of guard, TLS, and synchronization obligations across calls, drops, and returns |
| `analysis.rs` | Per-body hazard analysis and assembly of the function summary and block classifications |
| `solver.rs` | Direct-callee discovery, monomorphized summaries, exported summaries, and crate-wide call-graph solving |
| `lower.rs` | Deferral entry, exit, poison, and poll insertion with region coalescing and balanced control flow |
| `verify.rs` | Post-lowering checks for deferral balance, poll placement, unwind paths, and hazardous operations |
| `diagnostics.rs` | Preemption notes and summary report records |

`intrinsics.rs` gives atomic and intrinsic behavior one classification source for both the summary solver and body analysis. Atomic ordering facts feed acquire and release tracking in synchronization analysis.

Lock-guard recognition uses behavioral evidence from drop glue. A drop-glue summary with `HAS_UNACQUIRED_RELEASE` identifies a release operation in the guard's destruction behavior. The analysis uses this evidence with acquire-to-release paths to recognize guard lifetimes across wrapper types and call boundaries. Each `SyncTarget` retains up to four projected fields so nested lock targets remain distinguishable.

`provenance.rs` first scans eligible bodies for a linear-time fast path. Bodies that need full analysis use sparse facts propagated in reverse postorder. Top-level field masks retain field-specific guard and TLS facts through aggregate updates. `PointerOrigin` tracks whether an address remains task-private, has unknown raw provenance, or originates in TLS.

Pointer-copy, write, and swap operations (`PtrCopyTransfer` in `intrinsics.rs`) propagate `PointerOrigin::Tls` and guard obligations across both `#[rustc_intrinsic]` calls and un-inlined `core::ptr` wrappers at `-O0` (`INV-C5`). `ty_is_mut_outparam_carrier` recognizes `Pin<&mut Self>` alongside mutable references, raw mutable pointers, closures, and coroutines so guards stored into `Future` state across `Poll::Pending` stay tracked for concrete and `dyn Future` polls (`INV-R6`). `ty_is_tls_index_key` and `AbstractState::tls_value_locals` track TLS-derived copyable index keys (`PreemptValue` or `ThreadId`) and taint `&T` where `T: !Sync` returned by indexing or lookup calls, keeping stack-local task-private `RefCell` borrows (`BorrowRef`, `Ref`, `BorrowRefMut`, `RefMut`) preemptible while protecting outlined and inlined TLS-indexed pools (`INV-M2`).

`obligations.rs` classifies non-calling `SelfContainedDeferred` leaves (including TLS leaves and non-TLS leaves using pure or atomic intrinsics) as `FnRole::SectionLeaf` when async safepoints are active under optimization and cause/diagnostic emission is off. Those leaves remain `noinline` outside the safe section and omit `compiler_enter` and `compiler_exit` calls.

`solver.rs` composes summaries over the monomorphized direct-call graph. It solves recursive strongly connected components with a 12-iteration fixed-point cap and fails closed to `RequiresCallerDeferral` with `SummaryFlags::CALLER_MUST_POISON` if an SCC fails to converge (`INV-C6`). For `FnRole::BoundaryTrampoline` helpers, `trampoline_call_edges` resolves generic-parameter-dependent MIR call sites (including concrete `Future::poll` and wrapper helpers alongside closures and `FnDef` callbacks), maps callee argument obligations onto mutable out-parameter carriers of the trampoline, and propagates `RETURNS_*` flags only from call results reaching `RETURN_PLACE` (`compose.rs`). Indirect calls use the shared `indirect_shim_decision` policy from the summary type.

## 5. Layer 4A — LLVM Safepoint Backend

Code generation marks eligible functions with LLVM attributes based on their MIR summary. A `Preemptible` function with `SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL` receives `"rust-preempt-safe"`. A `Preemptible` function whose summary omits that flag receives `"rust-preempt-safe-leaf"`. A `SectionLeaf` function receives `"rust-preempt-section-leaf"`. Runtime internals and boundary roles are excluded from safe attributes.

In `compiler/rustc_llvm/llvm-wrapper/PassWrapper.cpp`, `isPreemptSafeInstructions` checks the instruction-level conditions required for a function to remain safe. The wrapper enforces `noinline` on `"rust-preempt-section-leaf"` functions, performs pre-optimization validation, and strips unsafe attributes before the cross-boundary inlining gate. Safe callers keep calls within the allowed safe boundary.

For mixed functions containing MIR-verified safe loops, `lower.rs` emits `preempt_region_safe` on safe backedges in `async` mode under optimization and `rustc_codegen_ssa` attaches `!rust.preempt.safepoint` metadata to eligible loop headers. At the final optimized codegen stage, `OutlineSafeLoopsPass` uses `llvm::CodeExtractor` to extract validated safe loops into internal `noinline` `"rust-preempt-safe"` functions (`*.preempt_loop`) placed in the platform safe section and removes redundant synchronous `compiler_poll_point` calls. The post-optimization `PreemptSafePointSanitizePass` then validates every optimized function, removes invalid safepoints and attributes, and emits the platform-specific safe section and PC metadata for functions that pass validation.

| Object format | Safe code section | Safepoint metadata |
| --- | --- | --- |
| Mach-O | `__TEXT,__preempt_safe` | Section bounds discovered from Mach-O headers |
| ELF | `.text.preempt_safe` | `.preempt_safepoints` PC sections on eligible instructions |
| PE / COFF | `.psafe` | Section bounds discovered from PE image headers |

## 6. Layer 4B — Runtime Deferral State and Tokens

`library/core/src/sync/preempt.rs` defines one `DeferState` for the current OS thread. It contains `depth`, `pending`, `send_state`, and `explicit_state`. The explicit state packs explicit deferral depth with `HARD_POLL_ACTIVE_BIT`. The send-state pointer refers to the active cross-thread `Send` guard counter when one exists.

Compiler-generated entry operations return a pointer token for the state they update.

| Runtime operation | Signature | Purpose |
| --- | --- | --- |
| Fast compiler entry | `compiler_enter_fast() -> *const DeferState` | Enters deferral and skips cause recording |
| Cause-aware compiler entry | `compiler_enter(cause_id: u32) -> *const DeferState` | Enters deferral and records the outermost cause |
| Token-based compiler exit | `compiler_exit_with(*const DeferState)` | Exits against the state returned by entry |

`compiler_exit_with` falls back to the current thread's `DeferState` when its token is null. A non-null token lets exit address the same state directly and skip another TLS lookup. The token keeps entry and exit paired when compiler lowering moves control across helper calls. `compiler_exit` operates directly on the current thread's state.

`try_enter_task_domain()` creates a task compiler-deferral domain during an active hard-poll window when explicit deferral depth and the cross-thread send depth are clear. The domain saves and restores compiler depth around a task poll, preserving the thread-level runtime state.

### Runtime C ABI (`library/std/src/sys/preempt.rs`)

When compiled with `cfg(preempt_compiler)`, `libstd` exports seven `extern "C"` hooks for the preemption runtime (`../preempt`) and low-level platform adapters.

- `__rust_preempt_defer_enter` and `__rust_preempt_defer_exit` and `__rust_preempt_defer_exit_slow`
- `__rust_preempt_defer_enter_send` and `__rust_preempt_defer_exit_send`
- `__rust_preempt_poll_point`
- `__rust_preempt_defer_is_pending`

## 7. Verification Gates

The verification plan groups checks by scope. Run the relevant tiers for the change and use the ecosystem scripts for integration coverage.

| Tier | Coverage | Entry points |
| --- | --- | --- |
| 0 | MIR analysis unit tests for domains, summary composition, synchronization, and obligations | `./x test compiler/rustc_mir_transform --test-args preempt::` |
| 1 | UI, LLVM codegen, tracked 336-check combinatorial invariant matrix (`preempt-invariant-matrix`), cross-crate/LTO/MIR-verify/stdlib-audit `run-make` tests, and incremental fingerprint checks | `./x test tests/ui/preempt tests/codegen-llvm/preempt tests/run-make/preempt-* --stage 1 --keep-stage 1 --keep-stage-std 1 --set rust.preempt-mode=hybrid` and `.preempt-plan/harness/check_verify_ich.sh` |
| 2 | Adversarial optimization-level and ecosystem stress coverage | `.preempt-plan/torture/run.sh` and `.preempt-plan/torture/run_ecosystem_stress.sh` |
| 3 | Ecosystem shim coverage and off-mode parity | `.preempt-plan/harness/check_ecosystem_shims.sh` and `.preempt-plan/harness/check_off_mode_parity.sh` |

The compiler test suite can be focused on `tests/ui/preempt`, `tests/codegen-llvm/preempt`, and `tests/run-make/preempt-*`. Incremental verification uses `-Z incremental-verify-ich`. Stage and mode options depend on the toolchain build used for the run.

### Building and Syncing `preempt-std`

```bash
# Full stage-1 hybrid toolchain build (compiler, hybrid libstd, rustdoc, clippy)
./x build compiler library rustdoc clippy --stage 1 --set rust.preempt-mode=hybrid

# Sync stage-1 into build/preempt-std-toolchain (linked as `preempt-std` in rustup)
.preempt-plan/harness/sync_preempt_std.sh

# Clean all stage-1 build directories while preserving stage0 and ci-llvm
./x clean --stage 0
```

### Syncing with Upstream `rust-lang/rust`

Keep preemption work as a clean history on top of `upstream/main` so future syncs avoid replaying legacy history. After rebasing or merging `upstream/main`, audit `git diff <old-base>..upstream/main` across `library/std/src/sync`, `library/std/src/sys/sync`, `library/std/src/sys/thread_local`, `library/std/src/thread`, and `compiler/rustc_middle/src/mir/syntax.rs` for new guard types, OS synchronization or TLS roots, or MIR variants. Bump `PREEMPT_SUMMARY_SCHEMA_VERSION` when query schemas change, run `./x clean` when `stage0` or `ci-llvm` bumps, and re-run all verification gates above.

## 8. Operating Modes

`-Z preempt-mode=off` is the default and leaves preemption instrumentation disabled. Enabled modes select the polling behavior.

| Mode | Behavior |
| --- | --- |
| `sync` | Inserts deferral around hazardous operations and synchronous polls on eligible loop backedges |
| `async` or `on` | Emits deferral regions and compiler-verified asynchronous safepoints |
| `hybrid` | Uses asynchronous safepoints for eligible functions and synchronous polls for safe loops in mixed functions |

`-Z preempt-poll-budget=<N>` sets the loop poll stride. `-Z preempt-diagnostics=<level>` controls summary and per-origin span diagnostics (`none`, `summary`, `detailed`). `-Z preempt-trace=<filter>` prints three-stage causal traces to stderr (`[preempt-trace][mir]` with per-block origin spans and multi-hop contributing callees, `[preempt-trace][shim]` for indirect reification decisions, and `[preempt-trace][llvm]` for `PassWrapper.cpp` section-leaf, `NoInline`, safe-loop outlining, and sanitizer verdicts) for functions matching `all`, `*`, or comma-separated substrings. `-Z preempt-summary-report=<path>` appends monomorphized JSONL summaries (including `instance`, `symbol`, `role`, decoded `flag_names`, argument masks, `indirect_shim`, and `origin_span`). Enabling `-Z preempt-diagnostics`, `-Z preempt-trace`, or `-Z preempt-summary-report` leaves generated MIR and LLVM IR unchanged. `-Z preempt-emit-causes=yes` enables runtime cause-site tables.

## 9. Documented Exceptions and Tradeoffs

- **Segmented stacks (`stacker`)** — `stacker` caches the native OS stack bottom per thread, so detached task stacks require `stacker::replace_stack_limit` synchronization (and a `#[cfg(preempt_compiler)]` Win32 fiber guard in `stacker`'s Windows backend). `stacker::maybe_grow`'s fast path runs at depth `0` inside `__preempt_safe`, while `stacker::grow` defers automatically across `psm::on_stack`.
- **Async runtime task-scoped TLS (`tokio`)** — Multiplexing tasks on a shared OS thread requires saving and restoring runtime context and `task_local!` slots across hard suspension via `preempt`'s `ScopeStack` and `defer::poll_future`.
- **Custom reference-count conservatism** — Behavioral `HAS_UNACQUIRED_RELEASE` detection excludes standard `Arc`, `Rc`, and `Weak` refcounts. Custom third-party refcounted types whose `Drop` executes a `Release` atomic without a preceding local `Acquire` are treated conservatively as lock guards when returned from an `Acquire`-containing constructor.
- **Out-of-line compiler helpers** — Marking `compiler_enter`, `compiler_enter_fast`, `compiler_exit`, `compiler_exit_with`, `compiler_poison`, and `compiler_poll_point` `#[inline(never)]` under `cfg(preempt_compiler)` keeps release ThinLTO compile times fast and shrinks IR footprint, while the single-lookup `*const DeferState` token eliminates the second TLS lookup on `compiler_exit_with`. Pure preemptible loops in `__preempt_safe` incur zero calls.
- **Conservative deferral zones** — Foreign FFI calls, inline assembly, `#[unsafe(naked)]` functions, `#[preempt_uninstrumented]` code, and panic unwinding execute deferred until returning to preemptible Rust code.
