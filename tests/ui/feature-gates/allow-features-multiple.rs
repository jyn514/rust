//@ compile-flags: -Z allow_features=lang_items -Z allow_features=rustc-private
#![feature(lang_items, rustc_private)] //~ ERROR `lang_items` is not in the list
fn main() {}
