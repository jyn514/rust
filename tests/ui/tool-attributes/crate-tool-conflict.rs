//@ aux-build: c2rust.rs

#![feature(register_tool)]
#![register_tool(c2rust)]

extern crate c2rust;
use c2rust::header;

#[c2rust::header = "operations.h"]
mod operations_h {}

#[c2rust::not_here]
mod other {}

fn main() {}
