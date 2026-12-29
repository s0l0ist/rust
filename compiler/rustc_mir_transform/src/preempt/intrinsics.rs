use rustc_hir::def_id::DefId;
use rustc_middle::mir::interpret::Scalar;
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Instance, TyCtxt, TypingEnv};
use rustc_span::{Spanned, sym};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PtrCopyTransfer {
    SrcToDst { src: usize, dst: usize },
    Bidirectional { a: usize, b: usize },
}

pub(crate) fn ptr_copy_transfer(tcx: TyCtxt<'_>, def_id: DefId) -> Option<PtrCopyTransfer> {
    if let Some(intrinsic) = tcx.intrinsic(def_id) {
        return match intrinsic.name {
            ty::Intrinsic::Rustc(name) => match name.as_str() {
                "copy" | "copy_nonoverlapping" => {
                    Some(PtrCopyTransfer::SrcToDst { src: 0, dst: 1 })
                }
                "typed_swap_nonoverlapping" => {
                    Some(PtrCopyTransfer::Bidirectional { a: 0, b: 1 })
                }
                _ => None,
            },
            _ => None,
        };
    }

    if tcx.crate_name(def_id.krate) != sym::core {
        return None;
    }

    let transfer = match tcx.item_name(def_id).as_str() {
        "copy" | "copy_nonoverlapping" => {
            PtrCopyTransfer::SrcToDst { src: 0, dst: 1 }
        }
        "write" | "write_unaligned" | "write_volatile" | "replace" => {
            PtrCopyTransfer::SrcToDst { src: 1, dst: 0 }
        }
        "swap" | "swap_nonoverlapping" => PtrCopyTransfer::Bidirectional { a: 0, b: 1 },
        _ => return None,
    };

    let path = tcx.def_path(def_id);
    let mut modules = path.data.iter().filter_map(|elem| match elem.data {
        rustc_hir::definitions::DefPathData::TypeNs(name) => Some(name),
        _ => None,
    });
    modules.next().is_some_and(|name| name.as_str() == "ptr").then_some(transfer)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub(crate) struct AtomicOrderingFlags {
    pub(crate) acquire: bool,
    pub(crate) release: bool,
}

pub(crate) fn is_atomic_rmw(name: &str) -> bool {
    [
        "atomic_cxchg",
        "atomic_xchg",
        "atomic_xadd",
        "atomic_xsub",
        "atomic_and",
        "atomic_or",
        "atomic_xor",
        "atomic_nand",
        "atomic_max",
        "atomic_min",
        "atomic_umax",
        "atomic_umin",
    ]
    .iter()
    .any(|prefix| name.starts_with(prefix))
}

pub(crate) fn atomic_intrinsic_ordering_flags<'tcx>(
    tcx: TyCtxt<'tcx>,
    args: ty::GenericArgs<'tcx>,
) -> AtomicOrderingFlags {
    let mut saw_ordering = false;
    let mut flags = AtomicOrderingFlags::default();
    for ct in args.consts() {
        let ty::ConstKind::Value(val) = ct.kind() else {
            continue;
        };
        let ty::Adt(adt, _) = val.ty.kind() else {
            continue;
        };
        if tcx.opt_item_name(adt.did()).is_none_or(|name| name.as_str() != "AtomicOrdering") {
            continue;
        }
        saw_ordering = true;
        match val.to_branch()[0].to_leaf().to_atomic_ordering() {
            ty::AtomicOrdering::Relaxed => {}
            ty::AtomicOrdering::Acquire => flags.acquire = true,
            ty::AtomicOrdering::Release => flags.release = true,
            ty::AtomicOrdering::AcqRel | ty::AtomicOrdering::SeqCst => {
                flags.acquire = true;
                flags.release = true;
            }
        }
    }
    if saw_ordering {
        flags
    } else {
        AtomicOrderingFlags { acquire: true, release: true }
    }
}

fn ordering_variant_flags(name: &str) -> Option<AtomicOrderingFlags> {
    match name {
        "Relaxed" => Some(AtomicOrderingFlags::default()),
        "Acquire" => Some(AtomicOrderingFlags { acquire: true, release: false }),
        "Release" => Some(AtomicOrderingFlags { acquire: false, release: true }),
        "AcqRel" | "SeqCst" => Some(AtomicOrderingFlags { acquire: true, release: true }),
        _ => None,
    }
}

fn ordering_flags_for_discriminant<'tcx>(
    tcx: TyCtxt<'tcx>,
    adt: ty::AdtDef<'tcx>,
    discriminant: u128,
) -> Option<AtomicOrderingFlags> {
    adt.variants().iter_enumerated().find_map(|(variant_idx, variant)| {
        (adt.discriminant_for_variant(tcx, variant_idx).val == discriminant)
            .then(|| ordering_variant_flags(variant.name.as_str()))
            .flatten()
    })
}

fn constant_ordering_discriminant(operand: &Operand<'_>) -> Option<u128> {
    let Operand::Constant(constant) = operand else {
        return None;
    };
    match constant.const_ {
        Const::Val(ConstValue::Scalar(Scalar::Int(value)), _) => Some(value.to_bits_unchecked()),
        _ => None,
    }
}

fn assignment_ordering_discriminant<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    block: BasicBlock,
    local: Local,
    ordering_adt: ty::AdtDef<'tcx>,
) -> Option<u128> {
    for statement in body.basic_blocks[block].statements.iter().rev() {
        let StatementKind::Assign(assignment) = &statement.kind else {
            continue;
        };
        let (destination, value) = &**assignment;
        if destination.local != local || !destination.projection.is_empty() {
            continue;
        }
        return match value {
            Rvalue::Use(operand, _) => constant_ordering_discriminant(operand),
            Rvalue::Aggregate(kind, _) => match &**kind {
                AggregateKind::Adt(def_id, variant_idx, ..) if *def_id == ordering_adt.did() => {
                    Some(ordering_adt.discriminant_for_variant(tcx, *variant_idx).val)
                }
                _ => None,
            },
            _ => None,
        };
    }
    None
}

fn call_block_for_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    def_id: DefId,
    call_args: &[Spanned<Operand<'tcx>>],
) -> Option<BasicBlock> {
    body.basic_blocks.indices().find(|&block| {
        let TerminatorKind::Call { func, args, .. } = &body.basic_blocks[block].terminator.kind
        else {
            return false;
        };
        let ty::FnDef(callee, _) = func.ty(&body.local_decls, tcx).kind() else {
            return false;
        };
        callee == def_id
            && args.len() == call_args.len()
            && args.iter().zip(call_args).all(|(actual, expected)| actual.node == expected.node)
    })
}

fn def_id_in_core_sync_atomic(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    if tcx.crate_name(def_id.krate) != sym::core {
        return false;
    }
    let path = tcx.def_path(def_id);
    let mut modules = path.data.iter().filter_map(|elem| match elem.data {
        rustc_hir::definitions::DefPathData::TypeNs(s) => Some(s),
        _ => None,
    });
    modules.next().is_some_and(|s| s.as_str() == "sync")
        && modules.next().is_some_and(|s| s.as_str() == "atomic")
}

pub(crate) fn call_atomic_ordering_flags<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    def_id: DefId,
    call_args: &[Spanned<Operand<'tcx>>],
) -> Option<AtomicOrderingFlags> {
    if tcx.crate_name(def_id.krate) != sym::core {
        return None;
    }

    let item_name = tcx.item_name(def_id);
    let name = item_name.as_str();
    let is_load = matches!(name, "load" | "atomic_load");
    let is_store = matches!(name, "store" | "atomic_store");
    let is_rmw = matches!(
        name,
        "compare_exchange"
            | "compare_exchange_weak"
            | "swap"
            | "fetch_add"
            | "fetch_sub"
            | "fetch_and"
            | "fetch_nand"
            | "fetch_or"
            | "fetch_xor"
            | "fetch_max"
            | "fetch_min"
            | "fetch_update"
            | "fence"
            | "atomic_compare_exchange"
            | "atomic_compare_exchange_weak"
            | "atomic_swap"
            | "atomic_add"
            | "atomic_sub"
            | "atomic_and"
            | "atomic_nand"
            | "atomic_or"
            | "atomic_xor"
            | "atomic_max"
            | "atomic_min"
            | "atomic_umax"
            | "atomic_umin"
    );
    if !is_load && !is_store && !is_rmw {
        return None;
    }
    if !def_id_in_core_sync_atomic(tcx, def_id) {
        return None;
    }

    let call_block = call_block_for_args(tcx, body, def_id, call_args);
    let mut saw_ordering = false;
    let mut flags = AtomicOrderingFlags::default();
    for argument in call_args {
        let arg_ty = argument.node.ty(&body.local_decls, tcx);
        let ty::Adt(adt, _) = arg_ty.kind() else {
            continue;
        };
        if !adt.is_enum()
            || tcx.item_name(adt.did()) != sym::Ordering
            || tcx.crate_name(adt.did().krate) != sym::core
        {
            continue;
        }
        saw_ordering = true;

        let discriminant = if let Some(value) = constant_ordering_discriminant(&argument.node) {
            value
        } else {
            let place = match &argument.node {
                Operand::Copy(place) | Operand::Move(place) if place.projection.is_empty() => {
                    Some(*place)
                }
                _ => None,
            }?;
            let block = call_block?;
            assignment_ordering_discriminant(tcx, body, block, place.local, adt)?
        };
        let resolved = ordering_flags_for_discriminant(tcx, adt, discriminant)?;
        flags.acquire |= resolved.acquire;
        flags.release |= resolved.release;
    }

    if !saw_ordering {
        return None;
    }
    if is_load {
        Some(AtomicOrderingFlags::default())
    } else if is_store {
        Some(AtomicOrderingFlags { acquire: false, release: flags.release })
    } else {
        Some(flags)
    }
}

pub(crate) fn is_non_async_safe_rustc_intrinsic(name: &str) -> bool {
    name.starts_with("atomic_cxchg")
        || name.starts_with("atomic_xchg")
        || name.starts_with("atomic_xadd")
        || name.starts_with("atomic_xsub")
        || name.starts_with("atomic_and")
        || name.starts_with("atomic_or")
        || name.starts_with("atomic_xor")
        || name.starts_with("atomic_nand")
        || name.starts_with("atomic_max")
        || name.starts_with("atomic_min")
        || name.starts_with("atomic_umax")
        || name.starts_with("atomic_umin")
        || name.starts_with("atomic_fence")
        || name.starts_with("atomic_singlethreadfence")
        || name.starts_with("volatile_")
}

pub(crate) fn rustc_intrinsic_requires_caller(name: &str) -> bool {
    is_atomic_rmw(name)
        || name == "atomic_fence"
        || name.starts_with("atomic_load")
        || name.starts_with("atomic_store")
        || name.starts_with("atomic_singlethreadfence")
        || name == "catch_unwind"
        || name.starts_with("preempt_")
        || name.starts_with("volatile_")
        || name.starts_with("unaligned_volatile_")
        || name == "nontemporal_store"
        || matches!(
            name,
            "abort"
                | "abort_immediate"
                | "breakpoint"
                | "resumable_breakpoint"
                | "const_allocate"
                | "const_deallocate"
                | "const_make_global"
                | "abstract_allocator_child_alloc"
                | "abstract_allocator_child_dealloc"
                | "va_arg"
                | "va_copy"
                | "va_end"
                | "return_address"
                | "autodiff"
                | "offload"
                | "offload_get_num_devices"
                | "copy"
                | "copy_nonoverlapping"
                | "write_bytes"
                | "raw_eq"
                | "compare_bytes"
                | "typed_swap_nonoverlapping"
                | "read_via_copy"
                | "write_via_move"
                | "simd_gather"
                | "simd_scatter"
                | "simd_masked_load"
                | "simd_masked_store"
        )
}

pub(crate) fn is_pure_llvm_intrinsic<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    instance: Instance<'tcx>,
) -> bool {
    let Some(link_name) = tcx.codegen_fn_attrs(def_id).symbol_name else { return false };
    let link_name = link_name.as_str();
    if !link_name.starts_with("llvm.") || llvm_intrinsic_has_effect(link_name) {
        return false;
    }
    let env = TypingEnv::fully_monomorphized();
    let sig = tcx.instantiate_bound_regions_with_erased(instance.ty(tcx, env).fn_sig(tcx));
    let output = sig.output();
    sig.inputs().iter().chain(std::iter::once(&output)).all(|ty| {
        !matches!(ty.kind(), ty::Ref(..) | ty::RawPtr(..)) && ty.is_preempt_value(tcx, env)
    })
}

pub(crate) fn def_id_is_pure_intrinsic(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    if let Some(intrinsic) = tcx.intrinsic(def_id) {
        if let ty::Intrinsic::Rustc(name) = intrinsic.name {
            return !rustc_intrinsic_requires_caller(name.as_str());
        }
    }
    if !tcx.is_foreign_item(def_id) {
        return false;
    }
    let Some(link_name) = tcx.codegen_fn_attrs(def_id).symbol_name else { return false };
    let link_name = link_name.as_str();
    if !link_name.starts_with("llvm.") || llvm_intrinsic_has_effect(link_name) {
        return false;
    }
    let sig = tcx.fn_sig(def_id).instantiate_identity().skip_norm_wip().skip_binder();
    let output = sig.output();
    sig.inputs()
        .iter()
        .chain(std::iter::once(&output))
        .all(|ty| !matches!(ty.kind(), ty::Ref(..) | ty::RawPtr(..)))
}

pub(crate) fn is_pure_register_intrinsic<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    instance: Instance<'tcx>,
) -> bool {
    match instance.def {
        ty::InstanceKind::LlvmIntrinsic(did) => is_pure_llvm_intrinsic(tcx, did, instance),
        ty::InstanceKind::Intrinsic(did) if did == def_id => {
            tcx.intrinsic(did).is_some_and(|intrinsic| {
                matches!(intrinsic.name, ty::Intrinsic::Rustc(name)
                    if name.as_str().starts_with("simd_")
                        && !rustc_intrinsic_requires_caller(name.as_str()))
            })
        }
        _ => false,
    }
}

pub(crate) fn llvm_intrinsic_has_effect(link_name: &str) -> bool {
    [
        "fence",
        "atomic",
        "ldxr",
        "stxr",
        "trap",
        "debugtrap",
        "eh.",
        "stacksave",
        "stackrestore",
        "coro.",
        "setcsr",
        "ldmxcsr",
        "stmxcsr",
        "pause",
        "yield",
        "wfe",
        "wfi",
        "sev",
        "hint",
        "prefetch",
        "clflush",
        "va_",
        "frameaddress",
        "returnaddress",
        "sponentry",
        "thread.pointer",
        "wasm.memory",
        "xsave",
        "xrstor",
        "readcyclecounter",
        ".ld",
        ".st",
        "load",
        "store",
        "gather",
        "scatter",
        "memcpy",
        "memmove",
        "memset",
        "assume",
        "lifetime",
    ]
    .iter()
    .any(|effect| link_name.contains(effect))
}
