# Preemption Formal Invariants

## Scope and interpretation

This specification formalizes 25 invariants across six domains. Each invariant states a property over an executing task, the MIR and LLVM transformations that represent it, and the runtime that may suspend and resume it.

The safety argument assumes same-thread task switching. A suspended task resumes on its creating OS thread. The runtime captures and restores the architectural state required by the platform. A preemption point is admitted only when compiler analysis and runtime PC filtering agree that the interrupted instruction is safe.

The verifier status below describes the inspected post-optimization MIR verifier in compiler/rustc_mir_transform/src/preempt/verify.rs. Target checks are proposed and are identified separately from existing checks.

## Four-Axis Completeness Methodology

The specification derives its coverage from four axes. The shared OS, hardware, and memory state space includes per-thread state, task switching, memory aliases, machine registers, signals, and platform unwind state. Closed syntactic induction covers all 14 compiler enums and their 140 variants. The seven MIR syntax enums contribute 70 variants. InstanceKind, ShimKind, ConstValue, GlobalAlloc, AggregateKind, and Operand contribute 40 variants, and TyKind contributes 30. Each construct receives an explicit analysis treatment. Compiler pipeline stage transitions track how obligations move through MIR analysis, lowering, optimization, LLVM verification, object metadata, and runtime admission. Safety and liveness duality requires each safety restriction to retain a useful path to preemption, with the paired progress invariants stating where execution must remain preemptible.

Two structural defenses address drift that static review cannot decide completely. Analysis matches over StatementKind, Rvalue, TerminatorKind, CastKind, NonDivergingIntrinsic, UnwindAction, and ProjectionElem must remain exhaustive with zero silent omissions. Post-optimization LLVM verification together with live SIGURG testing enforces the runtime safepoint protocol fail-closed.

## Domain 1 — Memory Model, Aliasing, and Task-vs-Thread Isolation

### INV-M1 — Thread-shared non-atomic state and reentrant aliases

**Formal statement.** For every dynamic access derived from a #[thread_local] static, LocalKey, an OS TLS key, mutable or non-Freeze static storage, and every borrow, raw pointer, or !Send clone derived from that access, the task remains deferred for the full live alias interval that could overlap execution of another task on the same OS thread. A copied Freeze + PreemptValue scalar may leave the root access preemptible when no alias or handle escapes. Every path that creates an alias, returns it, stores it, or moves it into a closure retains the obligation through its last relevant use and destructor.

**Hazard prevented.** Another task on the same OS thread could enter the same storage while the suspended task holds a RefCell borrow, accesses Cell or UnsafeCell, retains a raw pointer, or holds an Rc clone. Reentry can violate dynamic borrow and aliasing guarantees. An interrupt between non-atomic operations can expose a torn logical update.

**Enforcement layers.** Concrete MIR provenance tracks TLS roots, mutable and non-Freeze statics, derived locals, escapes, closure captures, return obligations, and drop liveness. Lowering brackets the live region with deferral. PreemptGuardFree models guard lifetime and PreemptValue excludes unsafe escaping values. Runtime task switches preserve the task's deferral state.

**Automated verifier check.** Current verify.rs checks active-depth balance, poll placement, cleanup-block polls, and protection around selected unsafe calls. It does not recompute TLS alias provenance or validate each derived alias's live interval. Phase B target adds MIR assertions that every TLS-derived non-PreemptValue borrow, raw pointer, and !Send clone has coverage through last use and drop. It also checks that copied scalar leaves remain at depth zero.

**Tradeoff and boundary.** Escaped or ambiguously live TLS handles may defer until function exit or poison the current task domain. Plain copied immutable values retain low latency. TLS accessed by foreign code follows INV-C4.

### INV-M2 — OS-thread-affined indexing of !Sync shared pools

**Formal statement.** Any shared reference &T where T: !Sync and &T: !Send, obtained from an unsafe Sync pool such as thread_local::ThreadLocal or regex_automata::Pool through ThreadId, TLS, or a Copy slot or key derived from either root, has PointerOrigin::Tls. The origin and obligation survive return across function boundaries and inlined indexing. The same rule applies when the reference is nested in a wrapper or returned aggregate. Stack-local and task-owned heap RefCell, Cell, and Rc values remain SafePrivate and preemptible when no thread-shared root reaches them.

**Hazard prevented.** A thread-affined pool can expose one slot to every logical task on its owner OS thread. Preemption while a task holds a reference to a non-Sync slot permits another task to access the same slot. A type-wide rule against every Ref or RefMut would also defer task-private borrows.

**Enforcement layers.** MIR origin propagation records TLS and ThreadId root reads, copied keys, indexed projections, and returned non-Send shared references. PointerOrigin::Tls is sticky through safe wrappers. Local stack and private allocations retain SafePrivate. Lowering attaches a tied-to-return obligation and covers the caller's live use and drop.

**Automated verifier check.** Current verify.rs has no pool-index or pointer-origin checks. Phase B target asserts that returned or inline &T values with T: !Sync and &T: !Send inherit Tls from a TLS or thread-identity key, and that a live value is covered by positive deferral depth. It also asserts depth zero for task-private stack and owned-heap RefCell, Cell, and Rc cases.

**Tradeoff and boundary.** Analysis may conservatively defer when dataflow has lost the key's precise root. Sync pool implementations remain responsible for their unsafe contracts. This invariant protects same-thread task multiplexing and does not repair an invalid pool implementation.

### INV-M3 — Conservative unresolved raw-pointer provenance

**Formal statement.** A raw pointer has PointerOrigin::UnknownRaw when analysis cannot prove its origin private. Sources include FFI results, mutable or non-Freeze statics, integer-to-pointer casts except null-page alignment sentinels in 0..=4096, non-pointer transmutes that can carry pointer bits, and opaque indirect calls. Dereference or escape of UnknownRaw is deferred or poisons the originating region according to control flow. A proven owning Send + PreemptGuardFree container may encapsulate internal heap pointers while ownership remains intact. PointerOrigin::Tls propagates strictly through every wrapper, including a Send wrapper such as EvilSendPtr.

**Hazard prevented.** A raw pointer can name thread-shared, foreign, or aliased state even when its type gives no ownership information. Treating Send as proof of private provenance could erase TLS affinity and permit a same-thread data race or aliasing violation.

**Enforcement layers.** Concrete MIR tracks pointer origins through assignments, aggregates, casts, transmute, calls, returns, and sinks. Analysis distinguishes known-private allocation and reference origins, UnknownRaw, and Tls. Summaries carry unknown-raw return and argument facts across crate boundaries. Lowering defers unsafe dereferences and poison escapes.

**Automated verifier check.** Current verify.rs does not inspect pointer origins or dereferences. Phase B target checks every tainted dereference and escape against active deferral or a latched poison state, checks approved private owning-container paths, and checks that Tls never downgrades through a Send wrapper.

**Tradeoff and boundary.** Opaque provenance can expand a deferred region and reduce latency. The null-page sentinel exception recognizes only the specified alignment range. The analysis does not prove soundness of external unsafe code or an invalid Send implementation.

### INV-M4 — Task-private interior mutability

**Formal statement.** A task-private Cell, RefCell, or Rc may be accessed while preemptible when its storage and every live alias are confined to that suspended task, and the runtime performs an atomic instruction-boundary suspension with full required register save and restore. The task resumes before it can observe a partially completed operation.

**Hazard prevented.** A blanket ban on interior mutability would unnecessarily make ordinary single-task local operations unpreemptible. The relevant hazard is reentrant access to shared storage, covered by INV-M1 and INV-M2.

**Enforcement layers.** MIR provenance distinguishes stack and task-owned heap storage from TLS, global, and unknown origins. Runtime suspension is restricted to verified PCs and restores architectural state. The scheduler preserves task ownership and pinning.

**Automated verifier check.** Current verify.rs cannot establish storage privacy or machine-state capture. Phase B target includes positive MIR assertions that task-private interior-mutable accesses remain at depth zero and negative assertions that rooted aliases are deferred under INV-M1 and INV-M2. Runtime register-state validation belongs to Phase C.

**Tradeoff and boundary.** This property relies on atomic suspension and complete machine-state capture under INV-R3. Reentrant signal handlers and foreign callbacks follow opaque-boundary rules.

## Domain 2 — Synchronization, Lock Ownership, and Liveness

### INV-S1 — Paired synchronization critical sections

**Formal statement.** If an acquire operation participates in a synchronization protocol protecting mutable state, execution from the successful Acquire, AcqRel, or SeqCst transition through its matching Release, AcqRel, or SeqCst transition remains deferred on every feasible CFG path. The relation is target-sensitive and supports nested sibling locks, four-field SyncTarget chains, and release by Drop. Failed CAS paths, retry loops, and disjoint critical sections receive only the deferral required by their own protocol.

Liveness dual with INV-L1. Pairing a synchronization acquire with a Drop release applies strictly to newly constructed or owned guard locals promoted after the acquire, never to Drop of a pre-existing handle passed by `&self` (such as a channel `Sender` or `Semaphore`). Repeated calls to the same non-atomic mixed acquire-and-release method do not form a critical-section pair, and raw acquire-to-release regions do not bridge across sibling coroutine fields (`ProjectionElem::Downcast` / exact coroutine root) or across `TerminatorKind::Yield` boundaries (guards held across `.await` are enforced by INV-R6).

**Hazard prevented.** A sibling task can run on the same worker thread between acquisition and release. It may self-deadlock, observe partially updated state, or corrupt a thread-identity keyed ownership protocol.

**Enforcement layers.** MIR synchronization analysis identifies atomic acquire and release blocks, UnsafeCell state, target identity, aliases, field chains, and drop releases. It computes CFG coverage and lowering brackets the matching region. OS lock roots use the same deferral ownership model.

**Automated verifier check.** Current verify.rs checks emitted enter and exit depth but does not validate acquire-release pairing or lock target identity. Phase B target verifies every recognized successful acquire-to-release path has positive depth, target matching survives nested fields and drops, and no feasible edge leaves the region early.

**Tradeoff and boundary.** Unmatched, ambiguous, or opaque protocols require conservative function or block deferral. The static pairing rule recognizes supported memory orderings and operation shapes. Inline assembly and FFI synchronization follow INV-C4.

### INV-S2 — Cross-call lock guard lifetime

**Formal statement.** The !PreemptGuardFree set is closed over explicit guard and thread-identity roots and excludes ordinary reference-count ownership as specified by INV-S4. For every acquire constructor returning a guard, HAS_UNACQUIRED_RELEASE remains true through the guard's live interval and is discharged only by behaviorally observed release in monomorphized drop_in_place. Analysis follows moves, aggregates, Option, Result, Poll, structs, tuples, Box<[T]>, HashMap, BTreeMap, &mut out-parameters, closure captures, and custom Drop implementations. A compositional relational `arg_to_arg_matrix` carries both third-party guard ownership and TLS pointer provenance across mutable carrier parameters through `HashMap::insert`, `Vec::push`, `VecDeque::push_back`, `mem::swap`, `mem::replace`, and `ptr::replace`.

**Hazard prevented.** A lock guard may cross calls, be nested in containers, or be released by a destructor. Ending deferral at the constructor boundary or losing ownership during a move leaves a self-deadlock window before unlock.

**Enforcement layers.** Structural PreemptGuardFree classification supplies the closed guard set. MIR ownership and drop analysis tracks release obligations and argument relationships across concrete monomorphized bodies. drop_in_place summaries identify release effects. Callers hold deferral through the guard's live lifetime.

**Automated verifier check.** Current verify.rs validates depth transitions after lowering but does not inspect guard ownership, wrapper aggregates, or release effects. Phase B target asserts continuous positive depth from acquire through the last observed release on every path, including unwind drops, and checks that the behavioral drop summary clears only its matching obligation.

**Tradeoff and boundary.** Unknown external drop behavior keeps the obligation live and can extend deferral to caller exit. Standard Arc, Rc, and Weak follow INV-S4. The design prioritizes lock safety when drop semantics cannot be proved.

### INV-S3 — Thread-identity decision stability

**Formal statement.** A decision whose safety depends on ThreadId equality remains stable while that decision protects thread-owned state. A live ThreadId and every copied or derived token that controls access to a thread-affined resource carries a tied obligation through its last relevant use and release.

**Hazard prevented.** Logical tasks share one OS thread identity. A sibling task can observe the same ID and be mistaken for the original owner, enabling reentrant access or making a lock wait on itself.

**Enforcement layers.** ThreadId and thread::current are semantic roots. MIR propagates root-derived decisions and token values, marks live values with return or argument obligations, and recognizes release paths. Lowering protects the decision and ownership interval.

**Automated verifier check.** Current verify.rs does not track ThreadId values or comparisons. Phase B target checks that a live thread-identity value cannot be separated from its protected operation by a poll and that its obligation reaches matching release.

**Tradeoff and boundary.** Hashing or integer conversion can obscure a token's origin. INV-C2 and INV-M3 require conservative treatment of such escapes. Thread identity does not identify a logical task.

### INV-S4 — Explicit standard refcount boundary

**Formal statement.** Standard Arc, Rc, and Weak operations do not set HAS_UNACQUIRED_RELEASE solely because drop decrements a count. A custom third-party refcount whose destructor performs an unacquired synchronization Release is conservatively treated as a lock guard when returned from an Acquire constructor. Classification follows recognized semantics and concrete behavior, not needs_drop alone.

**Hazard prevented.** Treating every refcount destructor as a lock release creates false obligations and broad deferral. Treating a custom acquire-release ownership token as an ordinary refcount can omit a required critical section.

**Enforcement layers.** Solver and MIR summaries exclude standard refcount wrappers from lock-guard classification. Concrete lock ADT discovery and release analysis inspect custom drop behavior and constructor pairing.

**Automated verifier check.** Current verify.rs checks neither refcount classification nor synchronization summaries. Phase B target asserts standard refcounts do not create HAS_UNACQUIRED_RELEASE and a custom refcount returned from a paired acquire remains guarded through its observed release.

**Tradeoff and boundary.** Unknown custom behavior can receive conservative guard treatment and increased latency. A user-defined unsafe refcount contract remains an external assumption.

## Domain 3 — Control Flow, Unwinding, Drop Suppression, and Type Erasure

### INV-C1 — Intra-function balance and unwind cleanup

**Formal statement.** On every reachable Return, TailCall, CoroutineDrop, and UnwindResume, active deferral depth is zero unless the task-domain poison bit explicitly records an intentionally non-returning or leaked state. Every UnwindAction::Continue edge has balanced ownership. Every unwind cleanup pad is excluded from poll insertion and asynchronous safe-PC admission. CFG joins preserve uncertainty conservatively.

Unwind-free `ManuallyDrop` ownership transfer in `MutexGuard::map`, `RwLockWriteGuard::map`, and third-party mapped-guard constructors preserves the release obligation through the returned guard-releasing type without false poisoning. True or partial leaks retain fail-closed poisoning under INV-C2.

**Hazard prevented.** Leaked or underflowed depth can leave a task permanently unpreemptible or expose a protected operation. Polls during cleanup can interrupt destructor and unwinder invariants.

**Enforcement layers.** Lowering emits balanced enter and exit operations and marks poison escapes. The post-optimization MIR verifier propagates Known(depth) or Unknown plus a latched poison bit across CFG successors. LLVM section verification and runtime PC filtering exclude cleanup pads.

**Automated verifier check.** Current verify.rs checks Return, UnwindResume, TailCall, CoroutineDrop, UnwindAction::Continue, unmatched exits, and polls in cleanup blocks. It merges divergent depths to Unknown and reports known positive depth at an unpoisoned exit. Phase B target also rejects unresolved Unknown at each non-poisoned exit and validates every cleanup successor and Drop unwind path.

**Tradeoff and boundary.** Poison permits a latched non-preemptible state after suppressed release or escape. It is a fail-safe with potentially unbounded latency. The verifier relies on lowering invariants.

### INV-C2 — Dynamic origin-block poison latch

**Formal statement.** If a hazardous TLS or guard obligation is dynamically abandoned through mem::forget, ManuallyDrop, union storage, a diverging call, a global or integer escape, PointerExposeProvenance, ptr::addr, or integer transmute, POISON_BIT is latched on the path that performs the escape. The latch applies at the origin block where escape becomes unavoidable. Cold conditional escape paths do not poison hot paths that do not take them.

**Hazard prevented.** Extending deferral to every exit can over-defer safe hot paths. Ending deferral after an actually leaked TLS alias or guard can permit unsafe same-thread reentry.

**Enforcement layers.** MIR poison dataflow tracks provenance, escape operations, path predicates, and liveness. Lowering inserts poison at the dynamic origin. BalanceState merges poison with logical OR so poison on one incoming path remains conservative after a merge.

**Automated verifier check.** Current verify.rs propagates explicit poison calls but does not establish that every listed escape has matching origin-block poison or that hot paths remain clean. Phase B target checks both properties over path-sensitive escape facts and verifies poison dominance from each escape origin to later polls.

**Tradeoff and boundary.** The poison latch may remain set until explicit runtime recovery. Integer-obfuscated escapes and unions can require conservative poison when analysis cannot distinguish a real escape from inert bits.

### INV-C3 — Indirect-call substitution and summary composition

**Formal statement.** An indirect target substituted for a direct callee preserves the target's preemption contract under Liskov substitution. The contract covers function pointers, closure-to-function-pointer coercions, and dyn Trait vtable calls through PreemptSummary::indirect_shim_decision. SELF_EMITS_POISON describes callee-side behavior independently from caller-side RETURNS_UNKNOWN_RAW. Untrusted function pointers and callback-struct calls defer at the call site until a trusted summary establishes a safe contract.

**Hazard prevented.** A caller may assume a callback is preemptible while its actual target enters a critical section, leaks a guard, or returns an unknown pointer. Combining independent poison and pointer-return facts can over-poison safe callbacks or miss a real escape.

**Enforcement layers.** Concrete call-graph summaries cover direct instances, reified function pointers, vtable methods, closures, and drop glue. A callee-side PreemptIndirect shim supplies a required obligation. Unknown targets use caller-side deferral.

**Automated verifier check.** Current verify.rs recognizes direct FnDef calls for runtime markers and protects opaque foreign calls, but does not validate indirect summary substitution, shim placement, or independence of poison and unknown-raw facts. Phase B target checks each known indirect call's substituted summary and call-site deferral for unresolved targets.

**Tradeoff and boundary.** Missing or ambiguous metadata causes caller-side deferral. This can reduce callback throughput while preserving the safety contract.

### INV-C4 — Opaque machine and foreign boundaries

**Formal statement.** Foreign ABI calls, InlineAsm, #[unsafe(naked)] bodies, compiler_builtins, external calls with missing metadata, and #[preempt_uninstrumented] bodies are classified as opaque by boundary kind. Their execution occurs under caller deferral unless a specific verified runtime exemption applies. A #[preempt_uninstrumented(trampoline)] callback propagates callback summaries and obligations across its entry boundary. Opaque boundaries never manufacture a Preemptible summary.

For a #[preempt_uninstrumented(trampoline)] boundary, MIR callback-edge resolution follows generic-parameter-dependent direct calls (including concrete Future::poll and wrapper helpers alongside Fn/FnMut/FnOnce closures and FnDef callbacks), projects callee out-parameter obligations onto mutable out-parameter carriers of the trampoline, and propagates RETURNS_* flags only from call destinations or mutated arguments that reach RETURN_PLACE.

**Hazard prevented.** Foreign code and hand-written machine code may use hidden TLS, locks, stack state, nonstandard calling conventions, or unreported callbacks. Missing summaries cannot establish safe interruption.

**Enforcement layers.** Concrete MIR classifies ABI and metadata boundaries. Runtime and trampoline attributes identify narrowly controlled code. The post-optimization verifier checks foreign calls and inline assembly for active deferral. LLVM section verification and runtime PC filtering exclude opaque code.

**Automated verifier check.** Current verify.rs detects foreign ABI calls, inline assembly, and compiler_builtins or preemption-runtime exemptions. It checks active depth around non-exempt foreign calls and non-cleanup inline assembly. It does not check naked bodies, missing external metadata, the two uninstrumented attributes, or callback propagation. Phase B target adds explicit MIR assertions for those classifications and trampoline summary composition.

**Tradeoff and boundary.** Opaque calls defer for their full dynamic extent. Verified runtime leaves are a narrow exception whose implementation and machine behavior require separate auditing.

### INV-C5 — Exhaustive MIR construct coverage

**Formal statement.** Every MIR construct in the exhaustive syntax coverage table receives an explicit treatment in Phase B. Analysis matches over StatementKind, Rvalue, TerminatorKind, CastKind, NonDivergingIntrinsic, and UnwindAction are exhaustive and contain zero catch-all wildcard arms. CopyNonOverlapping and the raw-memory intrinsics copy, write_bytes, typed_swap_nonoverlapping, read_via_copy, write_via_move, simd_gather, and simd_scatter propagate pointer provenance and memory effects. TailCall preserves call summaries and exit obligations. Discriminant reads and writes preserve relevant place and initialization facts. WrapUnsafeBinder, BoxDerefTransmute, and Subtype preserve operand provenance and type-erasure obligations. Assert and UnwindAction::Terminate preserve failure and cleanup edges. Calls through custom #[global_allocator] functions and panic hooks carry reentrancy effects.

**Hazard prevented.** A newly added MIR variant or an unclassified intrinsic can bypass provenance, deferral, poison, cleanup, or call-summary analysis. Reentrant allocator and panic-hook calls can expose shared runtime state during an operation that analysis treats as an ordinary leaf.

**Enforcement layers.** Phase B uses compiler-enforced exhaustive matches for all six syntax enums and assigns each arm an explicit propagation or proven-no-op rule. Concrete summaries cover the listed memory intrinsics and reentrant call boundaries. The post-optimization verifier checks that emitted obligations still cover the corresponding machine effects under INV-R1.

**Automated verifier check.** Phase B rejects wildcard fallback arms in the six analysis matches and exercises each variant's assigned treatment. Tests cover intrinsic pointer effects, discriminant operations, binder and cast propagation, TailCall summaries, assertion unwind actions, allocator reentrancy, and panic-hook reentrancy. A source-level variant count check compares the table with syntax.rs counts of 13 StatementKind, 13 Rvalue, 15 TerminatorKind, 12 CastKind, 2 NonDivergingIntrinsic, and 4 UnwindAction variants.

**Tradeoff and boundary.** Explicit review of new variants adds maintenance work when MIR evolves. A proven-no-op arm still needs a documented reason and remains subject to review when its semantics change. Foreign implementation details follow INV-C4 and INV-R5.

### INV-C6 — Interprocedural SCC monotonicity and fail-closed non-convergence

**Formal statement.** Every summary transfer function is monotone over the partial order induced by PreemptSummary::join, so SCC iteration reaches an order-independent fixed point when one exists. If an SCC does not converge within its iteration cap, every member receives the lattice top element, RequiresCallerDeferral together with CALLER_MUST_POISON. The top summary preserves caller-side deferral and poison obligations under all later summary composition.

**Hazard prevented.** A non-monotone transfer can make SCC results depend on iteration order. An iteration cap that returns a weaker summary can classify a recursive component as preemptible and lose a caller poison obligation.

**Enforcement layers.** Summary fields use monotone join operations and deterministic SCC member ordering. The solver applies the fail-closed top summary to every SCC member on non-convergence. Summary composition preserves CALLER_MUST_POISON and caller deferral through direct, indirect, callback, and cross-crate edges.

**Automated verifier check.** Current solver.rs iterates each SCC up to four rounds and, when it still changes, assigns RequiresCallerDeferral plus HAS_LOOP_OR_OPAQUE_CALL. That branch currently omits CALLER_MUST_POISON. Phase B must add the poison flag and verify monotonicity for each summary transfer, convergence independence under member order, and top-element assignment to every member after forced non-convergence.

**Tradeoff and boundary.** A non-convergent SCC becomes conservatively poisoned and can defer its callers for the task lifetime. The bounded iteration cap controls compile time and makes the top-element fallback part of the semantic contract.

## Domain 4 — Machine, Optimizer, and Runtime Boundary Safety

### INV-R1 — MIR and LLVM safepoint agreement

**Formal statement.** Every PC admitted for asynchronous suspension corresponds to a MIR-proven preemptible region after inlining and optimization. The LLVM verifier and runtime filter use the same fail-closed contract. isPreemptSafeInstructions accepts only instructions whose effects preserve this contract. Any unclassified instruction, unwind edge, atomic read-modify-write, volatile operation, foreign call, assembly, or deferral marker removes its function from the admitted safe set.

LLVM `PassWrapper.cpp` adds defense in depth by rejecting volatile `MemIntrinsic`, `AtomicMemIntrinsic`, and `IndirectBrInst` instructions.

**Hazard prevented.** LLVM transformations can invalidate MIR safety. A runtime PC table can admit a prologue, epilogue, cleanup pad, or mixed-effect function that MIR did not declare safe.

**Enforcement layers.** Concrete MIR determines function effects and poll locations. LLVM post-optimization verification validates allowlist leaves. isPreemptSafeInstructions is a fail-closed classifier. Object-format sections and runtime PcFilter agree on admitted PCs.

**Automated verifier check.** Current verify.rs checks MIR poll and deferral placement, not LLVM instructions or section membership. Phase B target makes MIR safe-region eligibility explicit and verifies its preconditions. Phase C adds post-optimization LLVM effect verification and checks every admitted leaf against the same effect set. Runtime rejects absent or malformed sections.

**Tradeoff and boundary.** The verifier demotes uncertain functions and may reduce asynchronous coverage. Correctness depends on running the LLVM pass after transformations that can alter the leaf body.

### INV-R2 — Inlining, memory barriers, and TLS hoisting

**Formal statement.** Inlining across a preemption boundary preserves caller and callee deferral contracts. Compiler and LLVM barriers prevent movement of protected operations across enter, exit, poison, poll, and domain-transition markers. TLS-derived values and address computations are not hoisted or reused across a task switch when semantics require a fresh task-domain access. Fast-path TLS reads remain eligible only when a leaf classification proves the value copied, immutable, and independent of a live alias.

**Hazard prevented.** Inlining can move a protected operation outside its region. Optimizers can hoist TLS access across a task switch and invalidate task-local assumptions. A missing barrier can expose intermediate state at a machine safepoint.

**Enforcement layers.** MIR lowering emits markers and boundary summaries. Inlining rules respect protected leaves and deferred callees. LLVM barriers constrain motion. Fast-path TLS leaf annotations preserve eligible scalar paths.

**Automated verifier check.** Current verify.rs validates marker depth after MIR optimization and rejects polls under active depth. It does not inspect machine-level motion, cross-boundary inline decisions, or TLS hoisting. Phase B target checks marker dominance and safe inline summaries in MIR. Phase C adds LLVM checks for barrier ordering, post-inline effects, and TLS address motion across task boundaries.

**Tradeoff and boundary.** Barriers and conservative non-inlining can increase code size and instruction cost. Only proven scalar TLS leaves receive the fast path.

### INV-R3 — Task domain, PC filter, registers, segmented stacks, and runtime TLS

**Formal statement.** A TaskDeferDomain transition saves and restores the exact parent depth and poison state, rejects active explicit guards when required, and creates a task-local compiler deferral domain for polling. PcFilter fails closed when its allowlist is absent, malformed, unsupported, or incomplete. Suspension captures and restores all architectural state required by the target ABI, including GPR, SIMD, AVX/XState, SVE, FP control/status, MXCSR, and the SysV red zone where applicable. Segmented stack transitions synchronize stacker::replace_stack_limit. Async runtimes that multiplex tasks on one OS thread snapshot, reset, and restore runtime task-scoped TLS such as ScopeStack.

**Hazard prevented.** Depth or poison can leak between tasks. An invalid PC can admit unsafe machine code. Incomplete register state can corrupt a resumed task. A stack switch can retain another task's stack limit. Runtime task-scoped TLS can expose one task's context to a sibling.

**Enforcement layers.** Tokenized runtime domain guards preserve raw depth and poison across normal return and unwind. Platform PcFilter parses verified sections and returns an empty filter on uncertainty. Architecture-specific context capture restores supported state. The stacker integration brackets stack-limit replacement. Runtime integrations maintain task-scoped TLS snapshots.

**Automated verifier check.** Current verify.rs verifies function-local MIR depth and poison propagation only. Phase B target checks compiler-emitted boundary calls, zero-depth entry preconditions, and poison-preserving MIR markers. Phase C adds runtime domain, PC filter, and register-state checks. Phase D closes cross-platform and runtime integration coverage for stack switching and task-scoped TLS.

**Tradeoff and boundary.** Platform assembly and OS capture APIs remain trusted components. stacker and tokio integrations require runtime cooperation. A missing platform capability disables asynchronous capture.

### INV-R4 — Same-thread signal protocol and DEFER_STATE self-reentrancy

**Formal statement.** DEFER_STATE assigns one writer to each field during signal handling. Normal task code mutates depth. The same-thread signal handler reads depth and sets pending. On entry, compiler_fence(Ordering::SeqCst) and the !rust.preempt.marker compiler barrier precede guarded operations. On exit, compiler_fence(Ordering::SeqCst) orders depth.store(0) before pending.load(). The signal handler performs only async-signal-safe work and uses zero heap allocation, locks, lazy LocalKey initialization, lazy dynamic-linker binding, or panics.

**Hazard prevented.** A signal can interrupt the current thread between deferral-state operations. Reentrant access to a mutable field, a torn ordering between depth and pending, or an unsafe handler operation can corrupt state or deadlock inside the signal context.

**Enforcement layers.** Runtime state layout enforces the single-writer field split. Enter and exit marker sequences provide the same-thread Dekker ordering and bracket guarded operations. The handler reads only the approved atomics and records pending work for a normal-context slow path. Eager symbol binding removes loader work from signal context.

**Automated verifier check.** Phase C checks the emitted fence and marker ordering around entry and exit, rejects forbidden handler callees and allocation or lock paths, and confirms that the handler only writes pending. Phase D runs live SIGURG stress tests that interrupt enter, guarded execution, and outermost exit on supported platforms.

**Tradeoff and boundary.** The handler records a pending request and relies on normal execution to reach the slow path. Unsupported atomic or signal semantics disable asynchronous preemption for that target.

### INV-R5 — Implicit OS and C state, lazy binding, stack probes, and unwind CFI

**Formal statement.** Suspension and resumption preserve errno and GetLastError() for the interrupted task. LLVM-synthesized libcalls, including memcpy, memmove, memset, memcmp, and 128-bit arithmetic helpers, remain outside the safepoint allowlist. PLT and dyld lazy-binding stubs remain outside that allowlist, while signal-handler symbols bind eagerly. Worker threads install SA_ONSTACK and sigaltstack so signal delivery does not consume the interrupted stack used by MachineFunction probe-stack prologues. Runtime assembly trampolines carry valid .eh_frame or __unwind_info CFI through catch_unwind.

**Hazard prevented.** An OS call can overwrite per-thread error state. A synthesized call or lazy resolver can enter unverified runtime code at a safepoint. A signal can exhaust the task stack during a probe prologue. Missing unwind metadata can prevent a panic from reaching catch_unwind through a trampoline.

**Enforcement layers.** The runtime saves and restores OS error state around task switches. The LLVM safepoint classifier rejects implicit libcalls and lazy-binding code. Worker initialization installs an alternate signal stack before enabling signals. Assembly trampolines publish platform-valid unwind metadata and preserve the unwind path into Rust.

**Automated verifier check.** Phase C inspects post-optimization call sites and rejects every listed libcall and lazy-binding stub from admitted PCs, verifies eager signal-handler symbol binding, and checks unwind sections for trampoline ranges. Phase D tests errno and GetLastError preservation, stack-probe signal delivery on SA_ONSTACK, and catch_unwind traversal across each supported trampoline format.

**Tradeoff and boundary.** Platform ABIs and loader behavior require target-specific evidence. A target with unavailable alternate-stack or unwind metadata support disables the affected asynchronous or unwind path.

### INV-R6 — Hard-suspended thread pinning and cross-poll Future obligations

**Formal statement.** A hard-suspended detached stack stays pinned to its creating OS worker thread until poll completion. Cached *const DeferState tokens, TLS addresses, and !Send locals remain on that worker thread for the full suspension interval. Obligations stored in Pin<&mut Self> coroutine state across Poll::Pending export guard_args_mask and tls_args_mask in the Future summary. dyn Future::poll vtables and TaskDeferDomain protect poll boundaries fail-closed when either mask or the poll summary is unknown.

Runtime poll trampolines annotated #[preempt_uninstrumented(trampoline)] (such as preempt::defer::poll_future) forward both guard_args_mask / tls_args_mask onto their Pin<&mut F> parameter and RETURNS_* / poison obligations from concrete <F as Future>::poll calls.

**Hazard prevented.** Resuming a detached stack on another worker invalidates TLS and DEFER_STATE addresses and can move !Send locals across threads. A guard or TLS obligation stored in coroutine state can outlive the poll call where analysis first observed it, leaving a later poll unprotected.

**Enforcement layers.** The scheduler pins a detached stack to its creating worker through poll completion. MIR summaries export argument masks for obligations retained in coroutine state. Vtable dispatch and TaskDeferDomain compose those masks at every poll boundary and defer when metadata is missing.

**Automated verifier check.** Phase B checks mask propagation through coroutine fields and Future summary composition, including dyn Future::poll. Phase C verifies poll-boundary domain transitions and fail-closed handling for unknown vtables. Phase D stresses suspended tasks across worker queues and asserts that detached stacks and TLS addresses remain worker-affine.

**Tradeoff and boundary.** Worker pinning can reduce work stealing and load balance. Unknown Future implementations receive conservative poll-boundary deferral until a trusted summary is available.

## Domain 5 — Toolchain Parity and Determinism

### INV-T1 — Strict zero-diff off mode

**Formal statement.** With -Zpreempt-mode=off, the compiler emits byte-identical LLVM IR and machine code relative to the agreed upstream baseline, emits no preemption metadata or runtime symbols, exposes no preemption library exports, performs no enabled preemption analysis with observable compile-time effects, and preserves runtime behavior and performance.

**Hazard prevented.** A disabled feature can still change code generation, public exports, fingerprints, compiler query behavior, or runtime overhead.

**Enforcement layers.** cfg(preempt_compiler) gates library and runtime changes. Compiler dispatch gates preemption queries before execution. Parity harnesses compare IR, symbols, metadata, and artifacts to the baseline.

**Automated verifier check.** Current verify.rs is not invoked as a semantic guarantee for disabled mode. Phase B target checks that MIR verification and instrumentation are unreachable when mode is off. Phase D runs the off-mode corpus and byte-level artifact parity against the pinned baseline.

**Tradeoff and boundary.** The guarantee depends on a stable pinned baseline, target, linker, and build configuration. Parity results do not establish enabled-mode soundness.

### INV-T2 — Incremental fingerprint determinism

**Formal statement.** For the same source, compiler configuration, target, and dependency metadata, preemption queries, summaries, trait results, and emitted artifacts have deterministic stable fingerprints. Repeated and incremental builds pass -Z incremental-verify-ich and produce zero ICEs or query-result instability.

**Hazard prevented.** Unstable iteration, hidden mutable query inputs, nondeterministic call-graph order, or incomplete summary invalidation can produce inconsistent builds or stale preemption decisions.

**Enforcement layers.** Queries use stable instance keys, deterministic SCC traversal and sorted dependencies, canonical trait-solver results, and explicit summary schema versions. Incremental verification runs across clean and reused caches.

**Automated verifier check.** Current verify.rs has no fingerprint or query dependency checks. Phase B target makes verifier traversal and diagnostics deterministic and adds stable-order assertions where it consumes CFG data. Phase D runs -Z incremental-verify-ich across clean and incremental builds and checks summary schema invalidation.

**Tradeoff and boundary.** Schema changes invalidate cached summaries and can increase rebuild time. Passing runs cover tested configurations and do not prove determinism for untested targets.

## Domain 6 — Progress and Non-Vacuity (Preemption Liveness)

### INV-L1 — Pure compute preemptibility

**Formal statement.** Pure compute loops execute at depth zero in the safepoint allowlist, including task-private unsafe slice loops, SIMD loops, and functions that drop Arc on exit. The loop body emits zero per-iteration deferral calls when it has no shared-state, guard, unknown-pointer, or opaque-call obligation.

Scoped TLS trampolines (such as preempt::tls::run_scoped) keep user output R free of false RETURNS_TLS_ORIGIN / RETURNS_GUARD taint when an internal enter callback returns a saved TLS pointer consumed by exit.

Channel and semaphore loops in both plain functions and lowered `async` coroutines keep pure CPU work between non-guard-returning `&self` calls (such as `Sender::try_send` and `Receiver::recv().await`) at depth zero even when the handles implement `Drop` with release atomics.

**Hazard prevented.** Conservative propagation can turn every loop into an uninterruptible region and make the safety design vacuous for CPU-bound tasks. Blanket treatment of unsafe memory access or Arc drop can also suppress useful preemption when the data is task-private and the drop has no lock-release obligation.

**Enforcement layers.** MIR provenance distinguishes task-private memory and standard Arc operations from TLS, unknown raw pointers, and lock guards. Lowering emits no per-iteration deferral for proven-private loops. The post-optimization LLVM classifier admits verified loop instructions and runtime PC filtering can suspend them.

**Automated verifier check.** Phase B checks MIR loop bodies at depth zero for pure scalar, unsafe slice, SIMD, and Arc-drop cases. Phase C verifies optimized loop bodies have no hidden opaque effects and contain no repeated deferral call. Phase D measures that live SIGURG interrupts can suspend each eligible loop.

**Tradeoff and boundary.** An unresolved alias, shared origin, or opaque operation removes the loop from this guarantee until its provenance is established.

### INV-L2 — Zero false vtable poisoning

**Formal statement.** Future::poll and Stream::poll_next vtables that return owned Send + PreemptGuardFree payloads emit zero PreemptIndirect { poison: true } shims sourced from UnknownRaw or cold SELF_EMITS_POISON summaries. Only a demonstrated live guard, TLS, unknown-raw escape, or callee poison obligation may require poisoning at that poll boundary.

Stream and Future vtables that invoke a run_scoped trampoline whose internal enter callback swaps a TLS pointer consumed by exit emit zero false PreemptIndirect { poison: true } shims.

Unwind-free `ManuallyDrop` transfers in mapped mutex guards, mapped rwlock guards, and third-party mapped guards preserve the returned release-owning type without false poisoning. True or partial leaks remain fail-closed under INV-C2.

**Hazard prevented.** A false poison shim can permanently suppress task preemption after a safe poll and can make progress depend on unrelated task completion. Treating owned, guard-free output as an escaped pointer also rejects valid poll boundaries.

**Enforcement layers.** Summary composition keeps caller poison independent from return provenance. Vtable summaries preserve owned Send + PreemptGuardFree output facts. MIR lowering emits a poison shim only for a live obligation, and LLVM verification confirms the emitted shim decision.

**Automated verifier check.** Phase B asserts zero poison shims for safe Future::poll and Stream::poll_next implementations and checks that UnknownRaw or cold SELF_EMITS_POISON alone does not poison the caller. Phase C inspects emitted vtable shims and confirms the rule after inlining and optimization.

**Tradeoff and boundary.** Missing vtable metadata remains fail-closed under INV-C3 and INV-R6. A trusted return classification must include the complete payload ownership and guard-free bounds.

### INV-L3 — No lost pending signals on outer exit

**Formal statement.** When a non-poisoned outermost deferred section exits and depth reaches zero, the runtime always loads pending after the depth.store(0). If a preemption signal arrived during deferral, the exit path invokes the runtime slow-path yield hook before continuing ordinary task execution.

**Hazard prevented.** A signal can arrive while depth is positive and leave pending set. If outer exit does not observe it after publishing depth zero, the signal has no later delivery event and the task may continue indefinitely without a scheduling point.

**Enforcement layers.** Exit lowering preserves the ordered depth-to-zero and pending-load sequence. The runtime slow path converts pending work into a yield request in normal task context. Poisoned tasks retain their fail-closed state under INV-C2 and do not enter the ordinary outer-exit path.

**Automated verifier check.** Phase C checks the post-store pending load and its branch to the slow-path yield hook in optimized machine code. Phase D delivers SIGURG during a deferred region and confirms the pending request causes a yield at outer exit across supported signal targets.

**Tradeoff and boundary.** The slow path adds work when a signal arrived during deferral. The runtime makes no bounded-latency claim for a section that never reaches its outer exit.

## Safety and Liveness Duality Matrix

Each row pairs a safety or infrastructure invariant with a nearby program that must retain useful preemption and the check that demonstrates progress.

| Safety or infrastructure invariant | Sharp safe preemptible neighbor program | Governing liveness check |
| --- | --- | --- |
| INV-M1 | Read an initialized `OnceLock::get()` or `LazyLock::deref()` value in a pure loop without a mutable alias. | INV-L1 verifies depth-zero execution for immutable reads and pure compute. |
| INV-M2 | Run task-private `RefCell` work in a loop with no TLS-rooted `!Sync` pool reference. | INV-L1 verifies private accesses do not acquire deferral. |
| INV-M3 | Iterate over a task-owned unsafe slice whose pointer does not escape. | INV-L1 checks the loop remains in the safepoint allowlist with no per-iteration deferral. |
| INV-M4 | Mutate a task-local `Rc<RefCell<_>>` between eligible loop polls. | INV-L1 checks depth zero for task-private interior mutability. |
| INV-S1 | Loop over channel `Sender` and `Receiver` calls with no acquired guard retained across an operation. | INV-L1 checks channel-handle loops remain at depth zero. |
| INV-S2 | Poll channel or semaphore handles across `&self` calls while holding no permit or lock guard. | INV-L1 checks handle drops do not create a false release obligation. Matrix cases `custom-guard-and-tls-in-generic-containers` and `mem-swap-replace-take-and-ptr-replace-guard` exercise relational propagation. |
| INV-S3 | Compare a cached `ThreadId` while operating only on task-private state. | INV-L1 checks the comparison path remains preemptible without a protected thread-owned resource. |
| INV-S4 | Clone and drop standard `Arc` values in a pure compute loop. | INV-L1 checks standard refcount operations add no per-iteration deferral. |
| INV-C1 | Recover from a caught panic after balanced cleanup, assert deferral depth is zero, then run a pollable loop. | INV-L1 checks recovery reaches depth zero. Matrix case `forget-closure-coroutine-capturing-dyn-any` exercises escape poisoning. |
| INV-C2 | Take a hot path that does not perform a conditional guard or TLS escape. | INV-L1 checks the unescaped path remains unpoisoned and at depth zero. |
| INV-C3 | Call a known safe Future or Stream vtable with an owned Send and guard-free payload. | INV-L2 checks zero false DeferOnly and Poison vtable shims. Matrix case `mapped-mutex-rwlock-and-custom-guard-no-false-poison` checks mapped guard returns. |
| INV-C4 | Invoke a verified trampoline with a pure callback that has no opaque effects. | INV-L2 checks the callback path emits no false poison shim. |
| INV-C5 | Exercise each proven-no-op syntax arm around a pure loop with zero unsupported effects. | INV-L1 checks eligible instructions remain preemptible after exhaustive classification. |
| INV-C6 | Use a pure mutually recursive function group whose summaries converge to Preemptible. | INV-L1 checks convergence and depth-zero execution independent of SCC member order. |
| INV-R1 | Keep `__preempt_safe` and section-leaf functions in distinct safe object sections through linker ICF. | INV-L1 plus object inspection checks their symbols remain separately admitted after linking. |
| INV-R2 | Run a pure loop with an initialized immutable TLS scalar read and no live alias. | INV-L1 checks optimizer motion leaves the loop and TLS fast path preemptible. |
| INV-R3 | Return through a nested task domain and `catch_unwind`, restoring the parent state to depth zero. | INV-L1 checks state restoration and subsequent polling after recovery. |
| INV-R4 | Receive a signal during deferral, exit the outer section, then resume at the normal slow-path yield point. | INV-L3 checks the pending signal causes a yield after depth reaches zero. |
| INV-R5 | Unwind through a supported runtime trampoline into `catch_unwind`, then verify depth zero and continue. | INV-L1 checks recovery and continued safe polling after trampoline unwind. |
| INV-R6 | Suspend and resume a channel-driven Future on its pinned worker while no permit or guard spans `Pending`. | INV-L1 checks pure work between polls remains preemptible with handle drops. Matrix case `cancelled-async-coroutine-guard-drop` checks cancellation cleanup. |
| INV-T1 | Compare enabled-mode pure-loop preemption with off-mode output parity. | INV-L1 checks enabled loops retain progress while parity checks preserve off-mode behavior. |
| INV-T2 | Rebuild a pure mutually recursive component incrementally and compare summaries and eligible poll points. | INV-L1 checks the stable summary still admits depth-zero progress. |

## Exhaustive 140-Variant Compiler Syntax Coverage Table

The tables enumerate every variant in the 14 compiler enums and their 140 variants. StatementKind, Rvalue, TerminatorKind, CastKind, NonDivergingIntrinsic, UnwindAction, ProjectionElem, AggregateKind, and Operand come from compiler/rustc_middle/src/mir/syntax.rs. InstanceKind and ShimKind come from compiler/rustc_middle/src/ty/instance.rs. ConstValue comes from compiler/rustc_middle/src/mir/consts.rs. GlobalAlloc comes from compiler/rustc_middle/src/mir/interpret/mod.rs. TyKind comes from compiler/rustc_type_ir/src/ty_kind.rs. “Propagate” means the analysis must carry control-flow, provenance, obligation, call, or unwind facts for that construct. “Hazardous” means the construct can introduce effects that require a deferral, poison, or explicit boundary decision. “Proven no-op” means the construct has no runtime effect relevant to preemption after its documented analysis role has been applied.

### StatementKind — 13 variants

| Variant | Invariant ID(s) | Required treatment |
| --- | --- | --- |
| Assign | INV-M1, INV-M2, INV-M3, INV-C5 | Propagate source rvalue origins, destination updates, escapes, and drop obligations. |
| FakeRead | INV-M1, INV-S2, INV-S3, INV-C5 | Propagate liveness and borrow-use facts while treating runtime execution as a proven no-op. |
| SetDiscriminant | INV-M1, INV-M3, INV-C5 | Hazardous write that updates enum state and preserves relevant destination provenance. |
| StorageLive | INV-M1, INV-S2, INV-C5 | Propagate local lifetime start and reset origin and obligation facts for the new storage instance. |
| StorageDead | INV-M1, INV-S2, INV-C5 | Propagate local lifetime end and close obligations only after live uses and drops complete. |
| StorageAlloc | INV-M1, INV-S2, INV-C5 | Propagate backing-storage creation and its distinct allocation provenance. |
| PlaceMention | INV-M1, INV-M3, INV-C5 | Propagate place computation and its roots, with no memory load. |
| AscribeUserType | INV-M3, INV-C5 | Proven no-op at runtime while preserving the typed place relation for analysis. |
| Coverage | INV-R1, INV-C5 | Propagate coverage metadata and verify that any emitted counter effect follows the LLVM safepoint rules. |
| Intrinsic | INV-M3, INV-C5 | Dispatch exhaustively to the NonDivergingIntrinsic treatment. |
| ConstEvalCounter | INV-C5 | Proven no-op at runtime and retained only for const-evaluation accounting. |
| Nop | INV-C5 | Proven no-op. |
| BackwardIncompatibleDropHint | INV-C1, INV-C5 | Proven no-op at runtime and preserve only its lint-analysis position. |

### Rvalue — 13 variants

| Variant | Invariant ID(s) | Required treatment |
| --- | --- | --- |
| Use | INV-M1, INV-M2, INV-M3, INV-C5 | Propagate operand origin, alias, and ownership facts through the use and retag mode. |
| Repeat | INV-M1, INV-M3, INV-C5 | Propagate the repeated operand origin to each aggregate element. |
| Ref | INV-M1, INV-M2, INV-S2, INV-C5 | Hazardous alias creation that ties the borrow obligation to its source and lifetime. |
| ThreadLocalRef | INV-M1, INV-M2, INV-R2, INV-C5 | Hazardous TLS root creation that assigns Tls origin and a live alias obligation. |
| RawPtr | INV-M1, INV-M3, INV-C5 | Hazardous pointer creation that preserves source provenance and later escape obligations. |
| Cast | INV-M3, INV-C5 | Dispatch exhaustively to CastKind and propagate provenance through every cast arm. |
| BinaryOp | INV-M3, INV-C5 | Propagate operand origins and classify pointer arithmetic and pointer comparisons explicitly. |
| UnaryOp | INV-M3, INV-C5 | Propagate operand origin through supported unary operations. |
| Discriminant | INV-C5 | Hazardous place read that preserves place provenance and explicitly models discriminant extraction. |
| Aggregate | INV-M1, INV-M2, INV-S2, INV-C5 | Propagate each field origin, guard obligation, TLS obligation, and drop relationship. |
| CopyForDeref | INV-M1, INV-M3, INV-C5 | Propagate the dereferenced place origin through the constrained temporary use. |
| WrapUnsafeBinder | INV-M3, INV-C5 | Propagate operand provenance and binder type information. |
| Reborrow | INV-M1, INV-M2, INV-S2, INV-C5 | Hazardous alias creation that preserves source origin and the reborrow lifetime obligation. |

### TerminatorKind — 15 variants

| Variant | Invariant ID(s) | Required treatment |
| --- | --- | --- |
| Goto | INV-C1, INV-C2, INV-C5 | Propagate depth, poison, and provenance state to the successor. |
| SwitchInt | INV-C1, INV-C2, INV-C5 | Propagate state to every feasible successor and preserve path-sensitive poison. |
| UnwindResume | INV-C1, INV-C5 | Hazardous unwind exit that checks balanced depth and cleanup state. |
| UnwindTerminate | INV-C1, INV-C5 | Hazardous terminal unwind action with explicit termination semantics. |
| Return | INV-C1, INV-C5 | Check exit obligations, returned provenance, and zero unpoisoned depth. |
| Unreachable | INV-C1, INV-C5 | Proven no successor at runtime while retaining its control-flow exit classification. |
| Drop | INV-C1, INV-S2, INV-C5 | Hazardous destructor call that propagates guard release, panic, and cleanup effects. |
| Call | INV-C3, INV-C4, INV-C5, INV-C6, INV-R5 | Hazardous call boundary that composes summaries and recognizes memory intrinsics, custom global allocators, and panic hooks as reentrant effects. |
| TailCall | INV-C1, INV-C3, INV-C5, INV-C6 | Hazardous call and exit that composes the target summary and preserves caller obligations. |
| Assert | INV-C1, INV-C5 | Hazardous conditional failure with explicit unwind and termination edges. |
| Yield | INV-C1, INV-R6, INV-C5 | Hazardous poll boundary that exports coroutine-state obligations and preserves resume and drop paths. |
| CoroutineDrop | INV-C1, INV-C5 | Hazardous coroutine exit that checks drop effects and deferral balance. |
| FalseEdge | INV-C1, INV-C5 | Propagate analysis state over the real successor and retain the imaginary edge only for borrow-check analysis. |
| FalseUnwind | INV-C1, INV-C5 | Propagate runtime state over the real successor and classify its imaginary unwind action explicitly. |
| InlineAsm | INV-C4, INV-R1, INV-C5 | Hazardous opaque machine boundary that requires caller deferral and fails LLVM allowlisting. |

### CastKind — 12 variants

| Variant | Invariant ID(s) | Required treatment |
| --- | --- | --- |
| PointerExposeProvenance | INV-M3, INV-C2, INV-C5 | Hazardous provenance exposure that tracks subsequent integer escape and poison. |
| PointerWithExposedProvenance | INV-M3, INV-C5 | Hazardous pointer reconstruction that yields UnknownRaw unless a supported origin proof applies. |
| PointerCoercion | INV-M2, INV-M3, INV-C5 | Propagate pointer origin through the coercion and honor the active MIR phase. |
| IntToInt | INV-M3, INV-C5 | Propagate integer-carried pointer bits and preserve escape taint. |
| FloatToInt | INV-M3, INV-C5 | Propagate operand facts and classify the result as non-pointer numeric data. |
| FloatToFloat | INV-C5 | Propagate the numeric value with no pointer origin. |
| IntToFloat | INV-M3, INV-C5 | Propagate operand facts and classify the result as non-pointer numeric data. |
| PtrToPtr | INV-M1, INV-M2, INV-M3, INV-C5 | Propagate pointer origin, including sticky Tls and UnknownRaw states. |
| FnPtrToPtr | INV-C3, INV-C4, INV-C5 | Propagate callable target identity and apply indirect-call or opaque-boundary summaries. |
| Transmute | INV-M3, INV-C2, INV-C5 | Hazardous bit reinterpretation that preserves possible pointer bits and escape obligations. |
| BoxDerefTransmute | INV-M1, INV-M3, INV-C5 | Hazardous pointer conversion that preserves the Box allocation origin and dereference obligation. |
| Subtype | INV-M3, INV-C5 | Proven runtime no-op that preserves the analysis relation between source and destination types. |

### NonDivergingIntrinsic — 2 variants

| Variant | Invariant ID(s) | Required treatment |
| --- | --- | --- |
| Assume | INV-C1, INV-C5 | Propagate the condition and model a false condition as an unreachable control-flow outcome. |
| CopyNonOverlapping | INV-M3, INV-C5 | Hazardous memory operation that tracks source and destination provenance and the copied byte range. |

### UnwindAction — 4 variants

| Variant | Invariant ID(s) | Required treatment |
| --- | --- | --- |
| Continue | INV-C1, INV-C5 | Propagate unwind ownership through the cleanup exit and verify balanced depth. |
| Unreachable | INV-C1, INV-C5 | Treat unwind as an invalid terminal edge and preserve explicit control-flow classification. |
| Terminate | INV-C1, INV-C5 | Treat unwind as a terminal process action and preserve the terminate reason. |
| Cleanup | INV-C1, INV-C5 | Propagate obligations through the cleanup block and exclude its instructions from poll admission. |

### ProjectionElem — 11 variants

| Variant | Invariant ID(s) | Required treatment |
| --- | --- | --- |
| Deref | INV-M1, INV-M3, INV-C5 | Hazardous dereference of pointer/reference provenance; propagates base sync target without collapsing distinct fields. |
| Field | INV-S1, INV-S2, INV-C5 | Propagate per-field guard masks and append `SyncTargetStep::Field` to preserve sibling lock and coroutine field isolation. |
| Index | INV-M2, INV-C5 | Propagate container origin and taint `!Sync` shared references indexed by TLS-derived keys (`tls_value_locals`). |
| ConstantIndex | INV-M1, INV-M3, INV-C5 | Propagate container origin and guard obligations across constant slice/array pattern indexing. |
| Subslice | INV-M1, INV-M3, INV-C5 | Propagate container origin and guard obligations across slice pattern subslice projections. |
| Downcast | INV-S1, INV-L1, INV-C5 | Append `SyncTargetStep::Variant` so enum and lowered `async` coroutine state variants remain isolated under `SyncTarget`. |
| OpaqueCast | INV-C5 | Proven no-op projection preserving base provenance and sync targets. |
| UnwrapUnsafeBinder | INV-M3, INV-C5 | Propagate base provenance, guard ownership, and sync targets out of the unsafe binder. |
| PhantomDeref | INV-C5 | Proven no-op borrow-check projection preserving base provenance and sync targets. |
| Wrap | INV-C5 | Propagate base provenance and guard obligations across place wrappers. |
| View | INV-C5 | Propagate base provenance and guard obligations across view-type field subsets. |

### InstanceKind — 5 variants

| Variant | Invariant ID(s) | Required treatment |
| --- | --- | --- |
| Item | INV-C3, INV-C5, INV-R1 | Analyze the callable body and compose its concrete summary. |
| Intrinsic | INV-C4, INV-C5, INV-R1 | Classify intrinsic effects at the call site and defer when no verified treatment exists. |
| LlvmIntrinsic | INV-C4, INV-C5, INV-R1 | Classify the lowered operation and admit only verified leaf effects. |
| Virtual | INV-C3, INV-C5, INV-L2 | Substitute the vtable summary, defer unknown targets, and avoid false poisoning for proven owned payloads. |
| Shim | INV-C3, INV-C5, INV-R1, INV-L2 | Apply the generated shim contract and verify its indirect-call decision against the summary. |

### ShimKind — 15 variants

| Variant | Invariant ID(s) | Required treatment |
| --- | --- | --- |
| VTable | INV-C3, INV-C5, INV-L2 | Preserve the virtual-call summary and emit no false DeferOnly or Poison decision for a proven safe target. |
| Reify | INV-C3, INV-C5, INV-L2 | Preserve the callable target and reification reason through function-pointer use. |
| FnPtr | INV-C3, INV-C5, INV-L2 | Compose the function-pointer call summary and its argument obligations. |
| ClosureOnce | INV-C3, INV-C5, INV-R6 | Preserve closure capture provenance and the call summary. |
| ConstructCoroutineInClosure | INV-M1, INV-M2, INV-S2, INV-C5, INV-R6 | Transfer capture origins and guard obligations into the constructed coroutine state. |
| ThreadLocal | INV-M1, INV-M2, INV-R2, INV-C5 | Mark the returned reference as TLS-derived and retain its live alias obligation. |
| FutureDropPoll | INV-S2, INV-C5, INV-R6 | Carry drop and guard obligations across each future poll boundary. |
| DropGlue | INV-C1, INV-S2, INV-C5 | Apply actual destructor release effects across normal and unwind paths. |
| Clone | INV-M1, INV-M3, INV-C5 | Preserve source provenance and model the concrete clone behavior. |
| FnAddrAsPtr | INV-C3, INV-M3, INV-C5 | Preserve known callable identity and pointer origin. |
| FnPtrFromPtr | INV-C3, INV-M3, INV-C5 | Preserve pointer origin and establish callable identity only from a proven source. |
| FnStaticInstance | INV-C3, INV-C5 | Preserve the known static callable identity in its instance summary. |
| FnStaticAsPtr | INV-C3, INV-M3, INV-C5 | Preserve the static callable identity through pointer conversion. |
| AsyncDropGlueCtor | INV-C5, INV-R6, INV-S2 | Carry drop obligations into the generated async drop state. |
| AsyncDropGlue | INV-C1, INV-C5, INV-R6, INV-S2 | Track destructor effects and obligations across coroutine suspension and cleanup. |

### ConstValue — 4 variants

| Variant | Invariant ID(s) | Required treatment |
| --- | --- | --- |
| Scalar | INV-C5, INV-M3 | Preserve scalar pointer provenance and callable identity when present. |
| ZeroSized | INV-C5 | Treat as a value with no memory access or runtime preemption effect. |
| Slice | INV-C5, INV-M3 | Follow the backing allocation and retain its relocation and pointer provenance. |
| Indirect | INV-C5, INV-M3 | Follow the allocation and offset while preserving contained pointer provenance. |

### GlobalAlloc — 5 variants

| Variant | Invariant ID(s) | Required treatment |
| --- | --- | --- |
| Function | INV-C3, INV-C5 | Resolve the InstanceKind and compose its callable summary. |
| VTable | INV-C3, INV-C5, INV-L2 | Preserve method summaries and require zero false DeferOnly or Poison decisions for safe entries. |
| Static | INV-C5, INV-M1, INV-M3 | Establish the static root and distinguish immutable, mutable, and thread-local access. |
| Memory | INV-C5, INV-M3 | Propagate allocation provenance through reads, relocations, and escapes. |
| TypeId | INV-C5 | Treat the type identifier as a value without inventing a memory or call effect. |

### AggregateKind — 7 variants

| Variant | Invariant ID(s) | Required treatment |
| --- | --- | --- |
| Array | INV-C5, INV-M1, INV-M3, INV-S2 | Propagate each element's origin and live guard obligation. |
| Tuple | INV-C5, INV-M1, INV-M3, INV-S2 | Preserve per-field provenance, aliases, and guard ownership. |
| Adt | INV-C5, INV-M1, INV-M3, INV-S1, INV-S2 | Preserve variant and field identity, union active-field facts, and per-field obligations. |
| Closure | INV-C5, INV-M1, INV-M2, INV-S2 | Transfer captured origins and obligations into closure state. |
| Coroutine | INV-C5, INV-M1, INV-M2, INV-R6, INV-S2 | Preserve field-specific obligations across yield, resume, and drop. |
| CoroutineClosure | INV-C5, INV-M1, INV-M2, INV-R6, INV-S2 | Preserve closure captures and their transfer into coroutine state. |
| RawPtr | INV-C5, INV-M3 | Preserve data and metadata origins and mark unresolved pointers UnknownRaw. |

### Operand — 4 variants

| Variant | Invariant ID(s) | Required treatment |
| --- | --- | --- |
| Copy | INV-C5, INV-M1, INV-M3 | Propagate the place origin and retain obligations for live aliases. |
| Move | INV-C1, INV-C5, INV-M1, INV-S2 | Transfer provenance and ownership, closing source obligations only after move and drop analysis. |
| Constant | INV-C5, INV-M3 | Apply the matching ConstValue and GlobalAlloc treatment to its value and relocations. |
| RuntimeChecks | INV-C5 | Propagate the compile-session check flag without adding an opaque call effect. |

### TyKind — 30 variants

| Variant | Invariant ID(s) | Required treatment in `preempt_ty_props` / `preempt_ty_walk_structural` |
| --- | --- | --- |
| Bool | INV-C5 | Treat as a primitive leaf with no structural properties. |
| Char | INV-C5 | Treat as a primitive leaf with no structural properties. |
| Int | INV-C5 | Treat as a primitive leaf with no structural properties. |
| Uint | INV-C5 | Treat as a primitive leaf with no structural properties. |
| Float | INV-C5 | Treat as a primitive leaf with no structural properties. |
| Adt | INV-C5, INV-M1, INV-M3, INV-S2 | Normalize and walk every field with applicable modes. Union traversal preserves `MODE_NON_SEND_SHARED_REF` along with the other applicable modes. |
| Foreign | INV-C4, INV-C5, INV-M3 | Treat as an opaque leaf and leave foreign-call and pointer-provenance obligations to their owning analyses. |
| Str | INV-C5 | Treat as an unsized primitive leaf with no structural properties. |
| Array | INV-C5, INV-M1, INV-M3, INV-S2 | Walk the element type with all pending modes. |
| Pat | INV-C5, INV-M1, INV-M3, INV-S2 | Walk the inner type with all pending modes. |
| Slice | INV-C5, INV-M1, INV-M3, INV-S2 | Walk the element type with all pending modes. |
| RawPtr | INV-C5, INV-M3 | Set pointer-or-reference containment and preserve raw-pointer provenance handling in MIR analysis. |
| Ref | INV-C5, INV-M1, INV-M2, INV-M3, INV-S3 | Set pointer-or-reference containment, detect immutable `!Send` shared references, and walk the inner type for function-pointer containment. |
| FnDef | INV-C3, INV-C5 | Treat as a callable leaf whose concrete body and summary are handled at the call site. |
| FnPtr | INV-C3, INV-C5 | Set pointer-or-reference and function-pointer properties for indirect-call analysis. |
| UnsafeBinder | INV-C5, INV-M3, INV-S2 | Recurse into the inner type while preserving all pending modes across the binder. |
| Dynamic | INV-C3, INV-C5, INV-L2 | Record pointer-or-reference containment and record owned dynamic content when the object is not preemption-safe to send. |
| Closure | INV-C5, INV-M1, INV-M2, INV-S2, INV-R6 | Walk `tupled_upvars_ty()` with full mode flags and retain captured origins and guard obligations. |
| CoroutineClosure | INV-C5, INV-M1, INV-M2, INV-S2, INV-R6 | Walk `tupled_upvars_ty()` with full mode flags and retain captured origins through coroutine construction. |
| Coroutine | INV-C5, INV-M1, INV-M2, INV-S2, INV-R6 | Walk `tupled_upvars_ty()` and the coroutine witness, including `!Send` checks and obligations across suspension and drop. |
| CoroutineWitness | INV-C5, INV-S2, INV-R6 | Inspect witness-contained types for captured borrows and guard obligations across suspension and drop. |
| Never | INV-C5 | Treat as a primitive leaf with no structural properties. |
| Tuple | INV-C5, INV-M1, INV-M3, INV-S2 | Walk every element with all pending modes and preserve per-element obligations. |
| View | INV-C5, INV-M1, INV-M3, INV-S2 | Walk the underlying ADT and the view's field-type tuple with applicable modes. |
| Alias | INV-C3, INV-C5, INV-M3, INV-S2 | Normalize and recurse. If normalization fails, set all still-requested properties conservatively. |
| Param | INV-C3, INV-C5, INV-M3, INV-S2 | Preserve unresolved generic obligations until monomorphization or fail closed when a property cannot be established. |
| Bound | INV-C5 | Preserve binder structure and defer property conclusions until the bound type is instantiated. |
| Placeholder | INV-C5 | Preserve placeholder status and defer property conclusions until the higher-ranked type is instantiated. |
| Infer | INV-C5 | Do not treat unresolved inference as proof of an empty property set. |
| Error | INV-C5 | Fail closed when an error type prevents a property conclusion. |

Phase B treats any arm that lacks an explicit row-level rule as a verifier failure. New variants require a table row, a concrete transfer or no-op justification, and a focused analysis assertion before the analysis match can be updated.

## Existing Test Coverage and Gap Map

The table maps concrete existing tests to the invariants they exercise. Coverage means a test contains an assertion or direct compiler/runtime check related to an invariant. It does not imply a complete proof. Phase B closes MIR analysis and verifier gaps. Phase C closes LLVM and runtime contract gaps. Phase D closes cross-target parity, incremental, and broad integration gaps.

| Coverage area | Existing files | Invariants | Exact remaining gap and phase |
| --- | --- | --- | --- |
| Exhaustive MIR syntax and construct treatment | `torture/compiler_invariants.rs`, [cases.rs](../../../../tests/run-make/preempt-mir-verify/cases.rs), [systemic_soundness_regressions.rs](../../../../tests/ui/preempt/systemic_soundness_regressions.rs) | INV-C5 | Existing tests cover selected provenance, calls, drops, and control-flow cases. Phase B adds a focused treatment assertion for each of the 59 syntax variants, checks all six analysis matches remain exhaustive, and rejects catch-all wildcard arms. |
| SCC summary fixed points and fail-closed fallback | `torture/compiler_invariants.rs`, [no_false_indirect_poison.rs](../../../../tests/ui/preempt/no_false_indirect_poison.rs), [rmake.rs](../../../../tests/run-make/preempt-mir-verify/rmake.rs) | INV-C6 | Existing fixtures exercise summary composition. Phase B adds transfer monotonicity, member-order independence, forced non-convergence coverage, and checks RequiresCallerDeferral plus CALLER_MUST_POISON on every SCC member. The current solver fallback omits CALLER_MUST_POISON. |
| Signal ordering, pending delivery, and outer-exit yield | `torture/task_domain_invariants.rs`, [task_domain_hard_poll.rs](../../../../tests/ui/preempt/task_domain_hard_poll.rs), [emit_causes_runtime.rs](../../../../tests/ui/preempt/emit_causes_runtime.rs) | INV-R4, INV-L3 | Existing fixtures cover task-domain restoration and hard-poll behavior. Phase C verifies field ownership, fences, marker placement, the post-depth-zero pending load, and the slow-path branch. Phase D adds live SIGURG interruption tests through enter, deferred execution, and outer exit. |
| Implicit OS state, synthesized calls, stack probes, and unwind metadata | [async_safepoints_elf.rs](../../../../tests/codegen-llvm/preempt/async_safepoints_elf.rs), [task_domain_hard_poll.rs](../../../../tests/ui/preempt/task_domain_hard_poll.rs), [naked_fn_deferral.rs](../../../../tests/ui/preempt/naked_fn_deferral.rs) | INV-R5 | Existing tests cover selected safepoint and assembly boundaries. Phase C checks error-state save and restore, implicit libcalls, eager signal-handler binding, alternate signal stacks, and trampoline CFI. Phase D covers target-specific loader, stack-probe, and catch_unwind behavior. |
| Combinatorial 25-invariant matrix | [rmake.rs](../../../../tests/run-make/preempt-invariant-matrix/rmake.rs), [matrix_runtime.rs](../../../../tests/run-make/preempt-invariant-matrix/matrix_runtime.rs), [matrix_codegen.rs](../../../../tests/run-make/preempt-invariant-matrix/matrix_codegen.rs) | INV-M1..M4, INV-S1..S4, INV-C1..C6, INV-R1..R2, INV-R4..R6, INV-L1..L3 | Tracked run-make matrix running 41 runtime cases across `(hybrid, async, sync, off) x (O0, O2)` (328 checks, including lowered `async` coroutine and plain channel-loop liveness), with `custom-guard-and-tls-in-generic-containers`, `mem-swap-replace-take-and-ptr-replace-guard`, `forget-closure-coroutine-capturing-dyn-any`, `mapped-mutex-rwlock-and-custom-guard-no-false-poison`, and `cancelled-async-coroutine-guard-drop`, plus optimized LLVM IR, `.o` section/symbol, loop-outlining, and vtable-shim checks in `(hybrid, async) x O2`. |
| Pure compute loops, channel-handle liveness, and coroutine isolation | [async_channel_loop_preemptible.rs](../../../../tests/ui/preempt/async_channel_loop_preemptible.rs), [hot_kernel_zero_defer.rs](../../../../tests/codegen-llvm/preempt/hot_kernel_zero_defer.rs), [arrow_priv_loop.rs](../../../../tests/ui/preempt/arrow_priv_loop.rs), [generic_mono.rs](../../../../tests/ui/preempt/generic_mono.rs), [mono_refinement.rs](../../../../tests/codegen-llvm/preempt/mono_refinement.rs) | INV-S1, INV-L1 | Verifies depth-zero execution for pure compute loops, `std::sync::mpsc` loops, and lowered `async move` channel loops with `Drop` handles while preserving deferral for MIR-inlined RAII lock guards inside coroutines. |
| Cross-poll Future obligations, trampoline callback flow, and vtable poison precision | [trampoline_future_and_scoped_return.rs](../../../../tests/ui/preempt/trampoline_future_and_scoped_return.rs), [cold_branch_poison_and_boundary_args.rs](../../../../tests/ui/preempt/cold_branch_poison_and_boundary_args.rs), [generic_mono.rs](../../../../tests/ui/preempt/generic_mono.rs), [callee_indirect_wrapping.rs](../../../../tests/ui/preempt/callee_indirect_wrapping.rs), [no_false_indirect_poison.rs](../../../../tests/ui/preempt/no_false_indirect_poison.rs), [task_domain_hard_poll.rs](../../../../tests/ui/preempt/task_domain_hard_poll.rs) | INV-C3, INV-C4, INV-R6, INV-L1, INV-L2 | Covers `Pin<&mut Self>` cross-poll lock guards (direct, `dyn Future`, and concrete `poll_future` trampolines), `run_scoped` return-flow filtering, `enter` upvar escapes, zero false vtable poison shims on `DirtyStream` and `ScopedStream`, and matrix case `cancelled-async-coroutine-guard-drop`. |
| Pure compute loops and non-vacuous preemption | [hot_kernel_zero_defer.rs](../../../../tests/codegen-llvm/preempt/hot_kernel_zero_defer.rs), [arrow_priv_loop.rs](../../../../tests/ui/preempt/arrow_priv_loop.rs), [generic_mono.rs](../../../../tests/ui/preempt/generic_mono.rs), [mono_refinement.rs](../../../../tests/codegen-llvm/preempt/mono_refinement.rs) | INV-L1 | Existing fixtures cover selected hot, private, and generic loops. Phase B adds depth-zero cases for unsafe slice and SIMD loops and Arc drop. Phase C verifies optimized loop bodies contain no hidden opaque effects or per-iteration deferral calls. Phase D interrupts each eligible loop with live SIGURG. |
| TLS roots, derived handles, indexed slots, and task-private cells | [tls_escape_deferral.rs](../../../../tests/ui/preempt/tls_escape_deferral.rs), [tls_indexed_refcell_and_cell.rs](../../../../tests/ui/preempt/tls_indexed_refcell_and_cell.rs), [scalar_atomic_and_tls_thread_id.rs](../../../../tests/ui/preempt/scalar_atomic_and_tls_thread_id.rs), [root_driven_provenance.rs](../../../../tests/ui/preempt/root_driven_provenance.rs), `torture/compiler_invariants.rs` | INV-M1, INV-M2, INV-M4, INV-S3 | Existing cases cover local versus TLS depth, escaped TLS pointers, returned Rc, copied TLS scalars, and outlined plus inlined pool indexing. Phase B closes general aggregate, closure, raw-pointer, and ThreadId key provenance assertions. Phase C validates runtime same-thread suspension. |
| Raw pointers, integer casts, transmute, and provenance poison | [ptr_int_poison.rs](../../../../tests/ui/preempt/ptr_int_poison.rs), [param_provenance_and_drop.rs](../../../../tests/ui/preempt/param_provenance_and_drop.rs), [dyn_unsizing_and_forget.rs](../../../../tests/ui/preempt/dyn_unsizing_and_forget.rs), [cold_branch_poison_and_boundary_args.rs](../../../../tests/ui/preempt/cold_branch_poison_and_boundary_args.rs), `torture/compiler_invariants.rs` | INV-M1, INV-M3, INV-C2 | Phase B closes source-to-sink origin coverage, integer sentinel boundaries, PointerExposeProvenance, union and ManuallyDrop paths, and origin-block poison dominance, with matrix case `forget-closure-coroutine-capturing-dyn-any`. Phase D adds target and optimization matrix coverage. |
| Lock pairing, guard propagation, container drops, and reference counts | [sync_paired_acquire_release.rs](../../../../tests/ui/preempt/sync_paired_acquire_release.rs), [third_party_lock_guards.rs](../../../../tests/ui/preempt/third_party_lock_guards.rs), [adversarial_ecosystem_patterns.rs](../../../../tests/ui/preempt/adversarial_ecosystem_patterns.rs), [catch_unwind_and_option_map.rs](../../../../tests/ui/preempt/catch_unwind_and_option_map.rs), `torture/compiler_invariants.rs`, [third_party_lock_guards.rs](../../../../tests/codegen-llvm/preempt/third_party_lock_guards.rs) | INV-S1, INV-S2, INV-S4 | Phase B closes all-path nested target matching, drop glue behavior, &mut out-parameter and closure capture propagation, compositional guard and TLS propagation in `custom-guard-and-tls-in-generic-containers` and `mem-swap-replace-take-and-ptr-replace-guard`, and standard versus custom refcount classification. Phase C covers mapped guards in `mapped-mutex-rwlock-and-custom-guard-no-false-poison`. Phase D expands unmodified third-party crate coverage. |
| Thread identity and thread-owned slot protocols | [scalar_atomic_and_tls_thread_id.rs](../../../../tests/ui/preempt/scalar_atomic_and_tls_thread_id.rs), [third_party_lock_guards.rs](../../../../tests/ui/preempt/third_party_lock_guards.rs), `torture/compiler_invariants.rs` | INV-M2, INV-S1, INV-S3 | Phase B closes key derivation and live-value lifetime checks through integer hashes and copied slots. Phase D adds ecosystem and stress coverage under hard task switching. |
| CFG balance, unwind, cleanup, and drop suppression | [unwind_balance.rs](../../../../tests/ui/preempt/unwind_balance.rs), [forget_guard_poison.rs](../../../../tests/ui/preempt/forget_guard_poison.rs), [cold_branch_poison_and_boundary_args.rs](../../../../tests/ui/preempt/cold_branch_poison_and_boundary_args.rs), [false_positive_regression_matrix.rs](../../../../tests/ui/preempt/false_positive_regression_matrix.rs), [cases.rs](../../../../tests/run-make/preempt-mir-verify/cases.rs), `torture/compiler_invariants.rs` | INV-C1, INV-C2, INV-C5 | Phase B closes Unknown depth exits, Drop unwind successors, origin-block poison, exhaustive construct treatment, and cold/hot path verifier checks. Phase D runs cases across all modes and optimization levels. |
| Indirect calls, callbacks, closures, vtables, and dynamic drop | [callee_indirect_wrapping.rs](../../../../tests/ui/preempt/callee_indirect_wrapping.rs), [indirect_and_closure_escape.rs](../../../../tests/ui/preempt/indirect_and_closure_escape.rs), [no_false_indirect_poison.rs](../../../../tests/ui/preempt/no_false_indirect_poison.rs), [dyn_unsizing_and_forget.rs](../../../../tests/ui/preempt/dyn_unsizing_and_forget.rs), [no_false_reify_poison_on_send.rs](../../../../tests/codegen-llvm/preempt/no_false_reify_poison_on_send.rs), `torture/compiler_invariants.rs` | INV-C3, INV-C4, INV-C6, INV-L2 | Phase B closes independent composition of SELF_EMITS_POISON and RETURNS_UNKNOWN_RAW, unknown callback-struct call-site deferral, trampoline summary propagation, SCC monotonicity, and false vtable poison. Phase C checks post-inline behavior. |
| FFI, assembly, naked functions, and uninstrumented attributes | [ffi_asm_indirect.rs](../../../../tests/ui/preempt/ffi_asm_indirect.rs), [naked_fn_deferral.rs](../../../../tests/ui/preempt/naked_fn_deferral.rs), [preempt_uninstrumented_attr.rs](../../../../tests/ui/preempt/preempt_uninstrumented_attr.rs), `torture/compiler_invariants.rs` | INV-C4, INV-R1 | Phase B closes missing-metadata, naked-body, and trampoline callback classification. Phase C checks machine code and allowlist exclusion for opaque boundaries. |
| LLVM safepoints, barriers, sections, and inlining | [async_safepoints_elf.rs](../../../../tests/codegen-llvm/preempt/async_safepoints_elf.rs), [defer_barrier_and_markers.rs](../../../../tests/codegen-llvm/preempt/defer_barrier_and_markers.rs), [passwrapper_leaf_inlining.rs](../../../../tests/codegen-llvm/preempt/passwrapper_leaf_inlining.rs), [inlined_safe_into_deferred_sanitized.rs](../../../../tests/codegen-llvm/preempt/inlined_safe_into_deferred_sanitized.rs), [no_safepoints_attr.rs](../../../../tests/codegen-llvm/preempt/no_safepoints_attr.rs), [hot_kernel_zero_defer.rs](../../../../tests/codegen-llvm/preempt/hot_kernel_zero_defer.rs) | INV-R1, INV-R2, INV-R4, INV-R5, INV-L1 | Existing LLVM tests emphasize ELF and selected inlining cases. Phase C closes post-optimization effect verification, signal marker ordering, synthesized call exclusion, and cross-format section agreement for Mach-O and PE. Phase D runs the platform matrix with stock CI LLVM. |
| Atomic operations, TLS fast paths, and code generation | [sync_paired_acquire_release.rs](../../../../tests/codegen-llvm/preempt/sync_paired_acquire_release.rs), [fast_atomic_and_local_key.rs](../../../../tests/codegen-llvm/preempt/fast_atomic_and_local_key.rs), [cell_singlethread_atomic.rs](../../../../tests/codegen-llvm/preempt/cell_singlethread_atomic.rs), [stdlib_no_poison.rs](../../../../tests/codegen-llvm/preempt/stdlib_no_poison.rs), [stdlib_runtime_no_poison.rs](../../../../tests/ui/preempt/stdlib_runtime_no_poison.rs) | INV-S1, INV-R2, INV-R4 | Phase B closes paired operation and local TLS origin proofs. Phase C closes optimizer motion, field ownership, and post-inline marker preservation. |
| Mode behavior, cross-crate summaries, LTO, and off-mode parity | [preempt_mode_cfg_and_on_alias.rs](../../../../tests/ui/preempt/preempt_mode_cfg_and_on_alias.rs), [mode_off_unchanged.rs](../../../../tests/ui/preempt/mode_off_unchanged.rs), [cross-crate rmake.rs](../../../../tests/run-make/preempt-cross-crate/rmake.rs), [upstream.rs](../../../../tests/run-make/preempt-cross-crate/upstream.rs), [downstream.rs](../../../../tests/run-make/preempt-cross-crate/downstream.rs), [opaque_up.rs](../../../../tests/run-make/preempt-cross-crate/opaque_up.rs), [opaque_down.rs](../../../../tests/run-make/preempt-cross-crate/opaque_down.rs), [LTO rmake.rs](../../../../tests/run-make/preempt-lto/rmake.rs), [LTO upstream.rs](../../../../tests/run-make/preempt-lto/upstream.rs), [LTO downstream.rs](../../../../tests/run-make/preempt-lto/downstream.rs), `harness/off_mode_corpus.rs`, `harness/check_off_mode_parity.sh` | INV-C3, INV-C4, INV-T1 | Phase D closes byte-level LLVM IR, symbol, metadata, export, and runtime artifact parity against the pinned baseline for the full corpus and target set. |
| Incremental fingerprints and deterministic query behavior | `harness/check_verify_ich.sh`, [rmake.rs](../../../../tests/run-make/preempt-mir-verify/rmake.rs), `torture/compiler_invariants.rs` | INV-T2 | Phase B closes deterministic verifier traversal and stable summary inputs. Phase D runs clean and incremental -Z incremental-verify-ich configurations and confirms invalidation after schema changes. |
| Task-domain poison and runtime state | `torture/task_domain_invariants.rs`, [task_domain_hard_poll.rs](../../../../tests/ui/preempt/task_domain_hard_poll.rs), `torture/README.md` | INV-R3, INV-R4, INV-R5, INV-R6, INV-C1, INV-C2, INV-L3 | Existing task-domain cases cover poison preservation, explicit-depth rejection, and normal and unwind restoration. Phase C closes full runtime state, signal protocol, OS state, poll-domain boundaries, PC filter, register capture, segmented stack, and task-scoped TLS behavior. Phase D adds live pending-signal delivery and worker-pinning checks. |
| Opaque calls, safepoint emissions, and generic hot loops | [emit_causes.rs](../../../../tests/codegen-llvm/preempt/emit_causes.rs), [emit_causes_runtime.rs](../../../../tests/ui/preempt/emit_causes_runtime.rs), [generic_mono.rs](../../../../tests/ui/preempt/generic_mono.rs), [arrow_priv_loop.rs](../../../../tests/ui/preempt/arrow_priv_loop.rs), [mono_refinement.rs](../../../../tests/codegen-llvm/preempt/mono_refinement.rs) | INV-C4, INV-R1, INV-R2, INV-L1 | Phase B closes MIR summary and generic-instance verifier conditions. Phase C closes optimizer and runtime agreement plus zero per-iteration deferral for eligible loops. Phase D measures cross-mode and cross-target behavior. |

Additional UI coverage comes from [systemic_soundness_regressions.rs](../../../../tests/ui/preempt/systemic_soundness_regressions.rs), [false_positive_regression_matrix.rs](../../../../tests/ui/preempt/false_positive_regression_matrix.rs), [stdlib_generic_wrapper.rs](../../../../tests/ui/preempt/stdlib_generic_wrapper.rs), [generic_mono.rs](../../../../tests/ui/preempt/generic_mono.rs), [no_false_indirect_poison.rs](../../../../tests/ui/preempt/no_false_indirect_poison.rs), and [sync_paired_acquire_release.rs](../../../../tests/ui/preempt/sync_paired_acquire_release.rs). The standard-library audit consists of [preempt-stdlib-audit/rmake.rs](../../../../tests/run-make/preempt-stdlib-audit/rmake.rs). The torture ecosystem fixture includes `torture/ecosystem_stress/Cargo.toml` and `torture/ecosystem_stress/src/main.rs`. The torture launchers are `torture/run.sh` and `torture/run_ecosystem_stress.sh`.

## Explicit Documented Soundness Boundaries

These assumptions are irreducible in the present design and require independent runtime or integration evidence.

1. **stacker segmented stacks.** Stack switching and native stack-limit probing use OS and platform code outside ordinary Rust MIR. The integration must synchronize stacker::replace_stack_limit across task suspension and resume. Unsupported transitions require deferred execution.
2. **tokio task-scoped TLS.** Tokio may keep poll context in OS-thread TLS while multiplexing tasks on a worker. Its integration must snapshot, reset, and restore ScopeStack and related task-scoped context at each hard task boundary.
3. **Integer-obfuscated cross-channel lock tokens.** If lock ownership crosses channels as integers, pointers, hashes, or opaque foreign state, MIR may lose the relation between acquire and release. Such paths require conservative deferral or an explicit trusted summary. The design does not infer a hidden token protocol from integer equality alone.
4. **Custom refcount latency conservatism.** Unknown custom reference-count destructors returned from acquire constructors may be treated as lock guards. This preserves safety while potentially extending deferral until a caller or destructor boundary proves release.
5. **Deferred critical-section latency.** TLS borrow intervals, lock ownership intervals, unknown raw-pointer operations, FFI, inline assembly, and cleanup paths can defer preemption indefinitely if the operation itself does not return. Safety takes precedence over a bounded latency claim for these regions.
6. **Linker ICF and COMDAT section isolation.** The compiler-to-linker handoff clears `unnamed_addr` on `__preempt_safe` and section-leaf symbols. Object-level inspection confirms that ICF and COMDAT handling keeps admitted sections isolated and their symbols distinct.
7. **Dynamic loading.** Each `dlopen`-loaded `cdylib` or `dylib` registers its `PcFilter` before execution can be preempted. Lazy PLT binding remains outside admitted safe PCs, and signal-handler symbols bind eagerly.
8. **Extended thread-local CPU control state.** The platform capture contract preserves `FPCR` and `MXCSR` rounding and exception modes, ARM SVE and SME state, and x86 AVX-512 opmask and AMX tile state whenever those features are enabled.
9. **Cross-thread cancellation.** `Drop` for a detached hard-suspended stack runs on its creating worker after safe same-thread resumption. Cancellation from another thread is queued to that worker or rejected until the stack can be resumed safely.
