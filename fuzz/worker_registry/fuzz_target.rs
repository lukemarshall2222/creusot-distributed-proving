//! libFuzzer entry of the target `worker_registry`; built by the package in `fuzz/libfuzzer/`.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| dp_fuzz::worker_registry::run(data));
