use rustc_macros::{Decodable, Encodable, HashStable_Generic};
use rustc_span::def_id::LocalDefId;
use rustc_span::{Symbol, sym};

/// Analogous to `BacktraceSkippable` in `std::sys::backtrace`
#[derive(Clone, Copy, Debug, Encodable, Decodable, HashStable_Generic)]
pub enum BacktraceSkippable {
    Fn(LocalDefId),
    Module(LocalDefId),
    SkipStart(LocalDefId),
    SkipEnd(LocalDefId),
}

pub const SKIPPABLE_STATIC_NAME: Symbol = sym::__rust_short_backtrace_symbols;
