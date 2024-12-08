use rustc_ast::expand::short_backtrace::{BacktraceSkippable, SKIPPABLE_STATIC_NAME};
use rustc_codegen_ssa::traits::StaticCodegenMethods;
use rustc_hir::LangItem;
use rustc_middle::mir::mono::CodegenUnit;
use rustc_middle::ty::TyCtxt;
use rustc_middle::ty::layout::LayoutOf;
use rustc_span::Symbol;

use crate::common::{AsCCharPtr, CodegenCx};
use crate::type_of::LayoutLlvmExt;
use crate::{BaseTypeCodegenMethods, ModuleLlvm, llvm};

#[allow(unsafe_op_in_unsafe_fn)]
pub(crate) unsafe fn codegen(
    tcx: TyCtxt<'_>,
    module_llvm: &mut ModuleLlvm,
    module_name: &str,
    items: &[BacktraceSkippable],
) {
    return;
    let cgu = tcx.arena.alloc(CodegenUnit::new(Symbol::intern(module_name)));
    let cx = CodegenCx::new(tcx, cgu, &module_llvm);
    // let llcx = &*module_llvm.llcx;
    // let llmod = module_llvm.llmod();

    let backtrace_item = tcx.require_lang_item(LangItem::BacktraceSkippable, None);
    // let ty = tcx.type_of(backtrace_item).skip_binder();
    // let backtrace_ty = cx.layout_of(ty).llvm_type(&cx);

    // let ptr_ty = cx.type_ptr();

    // let name = SKIPPABLE_STATIC_NAME.as_str();
    // let ll_g = llvm::LLVMRustGetOrInsertGlobal(llmod, name.as_c_char_ptr(), name.len(), ptr_ty);
    // llvm::set_visibility(ll_g, llvm::Visibility::from_generic(tcx.sess.default_visibility()));

    cx.codegen_static(backtrace_item);
}
