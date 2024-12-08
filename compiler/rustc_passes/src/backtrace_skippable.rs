//! Find items that can be skipped in short backtraces.

use rustc_ast::Attribute;
use rustc_ast::expand::short_backtrace::BacktraceSkippable;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::LocalDefId;
use rustc_middle::query::{LocalCrate, Providers};
use rustc_middle::ty::TyCtxt;
use rustc_span::sym;

pub(crate) fn provide(providers: &mut Providers) {
    providers.backtrace_skippable_symbols = skippable;
}

fn skippable<'tcx>(tcx: TyCtxt<'tcx>, _: LocalCrate) -> &'tcx [BacktraceSkippable] {
    // debug_assert_eq!(cnum, LOCAL_CRATE);

    let crate_items = tcx.hir_crate_items(());
    let iter = crate_items.owners().flat_map(|owner| {
        let attrs = tcx.hir().attrs(owner.into());
        attrs.iter().filter_map(move |attr| extract(tcx, attr, owner.def_id))
    });
    tcx.arena.alloc_from_iter(iter)
}

fn extract(tcx: TyCtxt<'_>, attr: &Attribute, def_id: LocalDefId) -> Option<BacktraceSkippable> {
    let constructor = match attr.ident()?.name {
        sym::rustc_begin_short_backtrace => BacktraceSkippable::SkipStart,
        sym::rustc_end_short_backtrace => BacktraceSkippable::SkipEnd,
        sym::rustc_skip_in_backtrace => match tcx.def_kind(def_id) {
            DefKind::Mod => BacktraceSkippable::Module,
            kind if kind.is_fn_like() => BacktraceSkippable::Fn,
            _ => return None,
        },
        _ => return None,
    };
    Some(constructor(def_id))
}
