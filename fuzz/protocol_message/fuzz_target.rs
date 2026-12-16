//! libFuzzer entry of the target `protocol_message`; built by the package in `fuzz/libfuzzer/`.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| dp_fuzz::protocol_message::run(data));
