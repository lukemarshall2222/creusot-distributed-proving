//! libFuzzer entry of the target `tcb_checkers`; built by the package in `fuzz/libfuzzer/`.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| dp_fuzz::tcb_checkers::run(data));
