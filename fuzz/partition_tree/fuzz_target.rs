//! libFuzzer entry of the target `partition_tree`; built by the package in `fuzz/libfuzzer/`.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| dp_fuzz::partition_tree::run(data));
