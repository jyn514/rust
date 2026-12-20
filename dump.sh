#!/bin/sh
set -ex
cd $(dirname $0)
# x b --stage 0 rustc_codegen_cranelift --keep-stage-std 0 
x b --keep-stage-std 0 --stage 0 compiler
RUSTC_LOG=rustc_codegen_cranelift=info,rustc_codegen_llvm=info x b --keep-stage-std 0 core
rm -rf tmp-rcgu
mkdir -p tmp-rcgu
cd tmp-rcgu
ar x ../build/host/stage1/lib/rustlib/x86_64-unknown-linux-gnu/lib/libcore-*.rlib
cgu=$(nm --plugin fuck-you -A -g --defined-only ./*.o | rg 9panic_fmt | cut -d: -f1)
dwarfdump -ka -M -vv -S any=panic_fmt "$cgu"
