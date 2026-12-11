//! Canonical JSON (RFC 8785, design decision D-7): the encoding of
//! evaluation raw data and manifests, as JSON Lines for records.
//!
//! Every value has one printed form: no white space, the members of an
//! object sorted by the UTF-16 code units of their names, strings with the
//! shortest escapes, and numbers as ECMAScript prints a double. `parse`
//! reads any JSON text of RFC 8259 that has no member twice;
//! `parse_canonical` reads the printed form of a value and nothing else
//! (R7.10 criteria 2, 3, 4 and 6).
//!
//! A number is a double, as in I-JSON: an integer is exact up to 2^53, and
//! `Json::uint` gives no number for a larger one. A hash or a larger
//! integer is written as a string.

use std::fmt;

/// The name of the encoding in an error.
pub const FORMAT: &str = "canonical-json";

/// Deepest nesting of arrays and objects that the parser accepts.
pub const MAX_DEPTH: usize = 64;

/// The largest integer below which every integer is a double.
pub const MAX_EXACT: u64 = 1 << 53;

/// A JSON value. The members of an object are in the canonical order and
/// no name is there twice; a number is finite. `object` and `number` are
/// the ways to build the two, so that equal values print equal bytes.
#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Number(f64),
    String(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

/// The order of member names (RFC 8785 section 3.2.3): by UTF-16 code
/// units, which is not the order of the UTF-8 bytes above U+FFFF.
fn name_order(a: &str, b: &str) -> std::cmp::Ordering {
    a.encode_utf16().cmp(b.encode_utf16())
}

impl Json {
    pub fn string(text: impl Into<String>) -> Json {
        Json::String(text.into())
    }

    /// A number, if it is finite. Minus zero is zero: the two print alike.
    pub fn number(value: f64) -> Option<Json> {
        value.is_finite().then_some(Json::Number(if value == 0.0 { 0.0 } else { value }))
    }

    /// An integer, if a double holds it exactly.
    pub fn uint(value: u64) -> Option<Json> {
        (value <= MAX_EXACT).then_some(Json::Number(value as f64))
    }

    /// An object of the members, in the canonical order; `None` if a name
    /// is there twice.
    pub fn object(members: impl IntoIterator<Item = (String, Json)>) -> Option<Json> {
        let mut members: Vec<(String, Json)> = members.into_iter().collect();
        members.sort_by(|a, b| name_order(&a.0, &b.0));
        members.windows(2).all(|w| w[0].0 != w[1].0).then_some(Json::Object(members))
    }

    /// The member `name` of an object.
    pub fn get(&self, name: &str) -> Option<&Json> {
        match self {
            Json::Object(members) => members.iter().find(|(n, _)| n == name).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::String(s) => Some(s),
            _ => None,
        }
    }

    /// The number as an integer, if it is one that a double holds exactly.
    pub fn as_uint(&self) -> Option<u64> {
        match self {
            Json::Number(n) if *n >= 0.0 && n.fract() == 0.0 && *n <= MAX_EXACT as f64 => Some(*n as u64),
            _ => None,
        }
    }
}

/// Why an input was refused, with the byte offset at which it was (R7.10
/// criterion 2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub what: &'static str,
    pub offset: usize,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{FORMAT}: {} at byte {}", self.what, self.offset)
    }
}

impl std::error::Error for Error {}

fn fail<T>(what: &'static str, offset: usize) -> Result<T, Error> {
    Err(Error { what, offset })
}

/// The digits and the decimal exponent of `d.ddd` times ten to the `x`.
fn scientific(text: &str) -> (String, i32) {
    let (mantissa, exponent) = text.split_once('e').expect("the format has an exponent");
    (mantissa.chars().filter(|c| *c != '.').collect(), exponent.parse().expect("the exponent is a number"))
}

/// The positive double `value` in full, if it has at most 18 digits: its
/// digits, without zeros at the end, and the decimal exponent of the
/// first one. A double is a whole number times a power of two, so the
/// digits are those of a whole number; one with more digits than fit is
/// no concern of the caller.
fn exact(value: f64) -> Option<(String, i32)> {
    let bits = value.to_bits();
    let fraction = bits & ((1 << 52) - 1);
    let (mut m, mut e) = match (bits >> 52) & 0x7ff {
        0 => (fraction, -1074),
        biased => (fraction | 1 << 52, biased as i32 - 1075),
    };
    let twos = m.trailing_zeros() as i32;
    m >>= twos;
    e += twos;
    // The value is m times two to the e, and m is odd.
    let (whole, tens): (u128, i32) = if e >= 0 {
        // Each five of m makes a ten with a two.
        let mut fives = 0;
        while fives < e && m % 5 == 0 {
            m /= 5;
            fives += 1;
        }
        if e - fives > 64 {
            return None;
        }
        (u128::from(m) << (e - fives), fives)
    } else {
        // m over two to the q is m times five to the q, over ten to the q.
        let q = -e;
        if q > 27 {
            return None;
        }
        (u128::from(m) * 5u128.pow(q as u32), -q)
    };
    let digits = whole.to_string();
    (digits.len() <= 18).then(|| {
        let exponent = digits.len() as i32 - 1 + tens;
        (digits, exponent)
    })
}

/// The shortest digits that read back as the positive double `value`,
/// with their decimal exponent. Where two numbers of that many digits are
/// as near to the double as each other, ECMAScript takes the one whose
/// last digit is even, and Rust's shortest print takes the upper one: the
/// double 1424953923781206.25 is 1424953923781206.2 and not ...206.3
/// (RFC 8785 appendix B).
fn shortest(value: f64) -> (String, i32) {
    let (digits, exponent) = scientific(&format!("{value:e}"));
    // Two numbers of k digits are as near as each other only if the
    // double has k + 1 digits and the last one is 5. The shortest print
    // has at most 17 digits.
    let k = digits.len();
    let Some((full, full_exponent)) = exact(value) else { return (digits, exponent) };
    if full.len() != k + 1 || !full.ends_with('5') || full_exponent != exponent {
        return (digits, exponent);
    }
    let lower = &full[..k];
    let last = lower.as_bytes()[k - 1];
    let even = if (last - b'0') % 2 == 0 {
        lower.to_string()
    } else if last == b'9' {
        // The upper one ends in zero: it has fewer digits, and Rust's
        // print is it or a shorter one.
        return (digits, exponent);
    } else {
        format!("{}{}", &lower[..k - 1], (last + 1) as char)
    };
    // The digits are a whole number: the exponent of their last digit.
    let scale = exponent - (k as i32 - 1);
    let reads_back = format!("{even}e{scale}").parse::<f64>().is_ok_and(|read| read == value);
    if reads_back { (even, exponent) } else { (digits, exponent) }
}

/// A double as ECMAScript's `Number::toString` prints it (RFC 8785
/// section 3.2.2.3): the shortest digits that read back as the number,
/// laid out without an exponent from 1e-6 up to 1e21.
fn print_number(value: f64, out: &mut String) {
    if value == 0.0 {
        out.push('0');
        return;
    }
    if value < 0.0 {
        out.push('-');
    }
    let (digits, exponent) = shortest(value.abs());
    let k = digits.len() as i32;
    // The value is 0.<digits> times ten to the n.
    let n = exponent + 1;
    if k <= n && n <= 21 {
        out.push_str(&digits);
        out.extend(std::iter::repeat_n('0', (n - k) as usize));
    } else if 0 < n && n <= 21 {
        out.push_str(&digits[..n as usize]);
        out.push('.');
        out.push_str(&digits[n as usize..]);
    } else if -6 < n && n <= 0 {
        out.push_str("0.");
        out.extend(std::iter::repeat_n('0', (-n) as usize));
        out.push_str(&digits);
    } else {
        out.push_str(&digits[..1]);
        if k > 1 {
            out.push('.');
            out.push_str(&digits[1..]);
        }
        out.push('e');
        out.push(if n > 0 { '+' } else { '-' });
        out.push_str(&(n - 1).abs().to_string());
    }
}

/// A string with the escapes of RFC 8785 section 3.2.2.2 and no other.
fn print_string(text: &str, out: &mut String) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{8}' => out.push_str("\\b"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\u{c}' => out.push_str("\\f"),
            '\r' => out.push_str("\\r"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

fn print_into(value: &Json, out: &mut String) {
    match value {
        Json::Null => out.push_str("null"),
        Json::Bool(true) => out.push_str("true"),
        Json::Bool(false) => out.push_str("false"),
        Json::Number(n) => print_number(*n, out),
        Json::String(s) => print_string(s, out),
        Json::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                print_into(item, out);
            }
            out.push(']');
        }
        Json::Object(members) => {
            // A value that was built by hand and not by `object` is put
            // in order here: the print is canonical whatever it is given.
            let mut members: Vec<&(String, Json)> = members.iter().collect();
            members.sort_by(|a, b| name_order(&a.0, &b.0));
            out.push('{');
            for (i, (name, member)) in members.into_iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                print_string(name, out);
                out.push(':');
                print_into(member, out);
            }
            out.push('}');
        }
    }
}

/// The canonical form of `value`.
pub fn print(value: &Json) -> String {
    let mut out = String::new();
    print_into(value, &mut out);
    out
}

/// One record of a JSON Lines file: the canonical form and a line feed. A
/// canonical form holds no line feed, so a line is a record.
pub fn print_line(value: &Json) -> String {
    let mut out = print(value);
    out.push('\n');
    out
}

struct Parser<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }

    fn space(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.at += 1;
        }
    }

    fn literal(&mut self, word: &'static [u8], value: Json) -> Result<Json, Error> {
        if self.bytes[self.at..].starts_with(word) {
            self.at += word.len();
            Ok(value)
        } else {
            fail("not a value", self.at)
        }
    }

    fn digits(&mut self) -> usize {
        let from = self.at;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.at += 1;
        }
        self.at - from
    }

    fn number(&mut self) -> Result<Json, Error> {
        let from = self.at;
        if self.peek() == Some(b'-') {
            self.at += 1;
        }
        let whole = self.at;
        match self.digits() {
            0 => return fail("a number needs a digit", self.at),
            n if n > 1 && self.bytes[whole] == b'0' => return fail("a number with a leading zero", whole),
            _ => {}
        }
        if self.peek() == Some(b'.') {
            self.at += 1;
            if self.digits() == 0 {
                return fail("a fraction needs a digit", self.at);
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.at += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.at += 1;
            }
            if self.digits() == 0 {
                return fail("an exponent needs a digit", self.at);
            }
        }
        let text = std::str::from_utf8(&self.bytes[from..self.at]).expect("a number is ASCII");
        match text.parse::<f64>().ok().and_then(Json::number) {
            Some(number) => Ok(number),
            None => fail("a number that no double holds", from),
        }
    }

    fn hex4(&mut self) -> Result<u32, Error> {
        let from = self.at;
        let digits = self.bytes.get(from..from + 4).filter(|d| d.iter().all(u8::is_ascii_hexdigit));
        let Some(digits) = digits else { return fail("an escape needs four hex digits", from) };
        self.at += 4;
        Ok(u32::from_str_radix(std::str::from_utf8(digits).expect("hex digits are ASCII"), 16).expect("four hex digits"))
    }

    fn string(&mut self) -> Result<String, Error> {
        self.at += 1;
        let mut out = String::new();
        loop {
            let from = self.at;
            while matches!(self.peek(), Some(b) if b != b'"' && b != b'\\' && b >= 0x20) {
                self.at += 1;
            }
            match std::str::from_utf8(&self.bytes[from..self.at]) {
                Ok(text) => out.push_str(text),
                Err(e) => return fail("not UTF-8", from + e.valid_up_to()),
            }
            match self.peek() {
                None => return fail("the input ends inside a string", self.at),
                Some(b'"') => {
                    self.at += 1;
                    return Ok(out);
                }
                Some(b'\\') => {
                    let escape = self.at;
                    self.at += 1;
                    let c = match self.peek() {
                        Some(b'"') => '"',
                        Some(b'\\') => '\\',
                        Some(b'/') => '/',
                        Some(b'b') => '\u{8}',
                        Some(b'f') => '\u{c}',
                        Some(b'n') => '\n',
                        Some(b'r') => '\r',
                        Some(b't') => '\t',
                        Some(b'u') => {
                            self.at += 1;
                            let first = self.hex4()?;
                            let code = if (0xd800..0xdc00).contains(&first) {
                                // A high surrogate needs its low one.
                                if !self.bytes[self.at..].starts_with(b"\\u") {
                                    return fail("a surrogate without its pair", escape);
                                }
                                self.at += 2;
                                let second = self.hex4()?;
                                if !(0xdc00..0xe000).contains(&second) {
                                    return fail("a surrogate without its pair", escape);
                                }
                                0x10000 + ((first - 0xd800) << 10) + (second - 0xdc00)
                            } else {
                                first
                            };
                            match char::from_u32(code) {
                                Some(c) => {
                                    out.push(c);
                                    continue;
                                }
                                None => return fail("a surrogate without its pair", escape),
                            }
                        }
                        _ => return fail("not an escape", escape),
                    };
                    self.at += 1;
                    out.push(c);
                }
                Some(_) => return fail("a control character in a string", self.at),
            }
        }
    }

    fn value(&mut self, depth: usize) -> Result<Json, Error> {
        if depth > MAX_DEPTH {
            return fail("nested too deep", self.at);
        }
        match self.peek() {
            None => fail("the input ends before a value", self.at),
            Some(b'n') => self.literal(b"null", Json::Null),
            Some(b't') => self.literal(b"true", Json::Bool(true)),
            Some(b'f') => self.literal(b"false", Json::Bool(false)),
            Some(b'"') => self.string().map(Json::String),
            Some(b'-' | b'0'..=b'9') => self.number(),
            Some(b'[') => {
                self.at += 1;
                let mut items = Vec::new();
                self.space();
                if self.peek() == Some(b']') {
                    self.at += 1;
                    return Ok(Json::Array(items));
                }
                loop {
                    self.space();
                    items.push(self.value(depth + 1)?);
                    self.space();
                    match self.peek() {
                        Some(b',') => self.at += 1,
                        Some(b']') => {
                            self.at += 1;
                            return Ok(Json::Array(items));
                        }
                        _ => return fail("expected `,` or `]`", self.at),
                    }
                }
            }
            Some(b'{') => {
                self.at += 1;
                let mut members: Vec<(String, Json)> = Vec::new();
                self.space();
                if self.peek() == Some(b'}') {
                    self.at += 1;
                    return Ok(Json::Object(members));
                }
                loop {
                    self.space();
                    let name_at = self.at;
                    if self.peek() != Some(b'"') {
                        return fail("expected a member name", self.at);
                    }
                    let name = self.string()?;
                    // A member twice is refused where the second one is
                    // (R7.10 criterion 6).
                    if members.iter().any(|(n, _)| *n == name) {
                        return fail("a member twice", name_at);
                    }
                    self.space();
                    if self.peek() != Some(b':') {
                        return fail("expected `:`", self.at);
                    }
                    self.at += 1;
                    self.space();
                    members.push((name, self.value(depth + 1)?));
                    self.space();
                    match self.peek() {
                        Some(b',') => self.at += 1,
                        Some(b'}') => {
                            self.at += 1;
                            members.sort_by(|a, b| name_order(&a.0, &b.0));
                            return Ok(Json::Object(members));
                        }
                        _ => return fail("expected `,` or `}`", self.at),
                    }
                }
            }
            Some(_) => fail("not a value", self.at),
        }
    }
}

/// Reads one JSON text of at most `limit` bytes, in any layout. An input
/// over the limit is refused before anything is read (R7.10 criterion 5);
/// a member twice and bytes after the value are refused (criterion 6).
pub fn parse(bytes: &[u8], limit: usize) -> Result<Json, Error> {
    if bytes.len() > limit {
        return fail("over the size limit", limit);
    }
    let mut parser = Parser { bytes, at: 0 };
    parser.space();
    let value = parser.value(0)?;
    parser.space();
    if parser.at < bytes.len() {
        return fail("bytes after the value", parser.at);
    }
    Ok(value)
}

/// Reads the canonical form of a value and nothing else: an input that
/// parses to a value with another print is refused at the first byte that
/// differs (R7.10 criterion 8).
pub fn parse_canonical(bytes: &[u8], limit: usize) -> Result<Json, Error> {
    let value = parse(bytes, limit)?;
    crate::canonical_check::check(FORMAT, bytes, print(&value).as_bytes())
        .map_err(|e| Error { what: "not the canonical form of its value", offset: e.offset })?;
    Ok(value)
}

/// The records of a JSON Lines file: every line the canonical form of a
/// value, and every line ended by a line feed. An offset of an error is
/// one in the whole input.
pub fn parse_lines(bytes: &[u8], limit: usize) -> Result<Vec<Json>, Error> {
    if bytes.len() > limit {
        return fail("over the size limit", limit);
    }
    let mut out = Vec::new();
    let mut base = 0;
    while base < bytes.len() {
        let Some(length) = bytes[base..].iter().position(|b| *b == b'\n') else {
            return fail("a record is not followed by a line feed", bytes.len());
        };
        let record = parse_canonical(&bytes[base..base + length], limit)
            .map_err(|e| Error { what: e.what, offset: base + e.offset })?;
        out.push(record);
        base += length + 1;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    // Feature: creusot-distributed-proving, Property 34: Exchanged formats parse strictly and print canonically
    // P-ID: P7.10.3

    fn printed(value: f64) -> String {
        print(&Json::number(value).unwrap())
    }

    // The table of RFC 8785 appendix B: doubles by their bits.
    #[test]
    fn numbers_print_as_the_standard_says() {
        for (bits, text) in [
            (0x0000_0000_0000_0000u64, "0"),
            (0x8000_0000_0000_0000, "0"),
            (0x0000_0000_0000_0001, "5e-324"),
            (0x8000_0000_0000_0001, "-5e-324"),
            (0x7fef_ffff_ffff_ffff, "1.7976931348623157e+308"),
            (0xffef_ffff_ffff_ffff, "-1.7976931348623157e+308"),
            (0x4340_0000_0000_0000, "9007199254740992"),
            (0xc340_0000_0000_0000, "-9007199254740992"),
            (0x4430_0000_0000_0000, "295147905179352830000"),
            (0x44b5_2d02_c7e1_4af5, "9.999999999999997e+22"),
            (0x44b5_2d02_c7e1_4af6, "1e+23"),
            (0x44b5_2d02_c7e1_4af7, "1.0000000000000001e+23"),
            (0x444b_1ae4_d6e2_ef4e, "999999999999999700000"),
            (0x444b_1ae4_d6e2_ef4f, "999999999999999900000"),
            (0x444b_1ae4_d6e2_ef50, "1e+21"),
            (0x3eb0_c6f7_a0b5_ed8c, "9.999999999999997e-7"),
            (0x3eb0_c6f7_a0b5_ed8d, "0.000001"),
            (0x41b3_de43_5555_5553, "333333333.3333332"),
            (0x41b3_de43_5555_5554, "333333333.33333325"),
            (0x41b3_de43_5555_5555, "333333333.3333333"),
            (0x41b3_de43_5555_5556, "333333333.3333334"),
            (0x41b3_de43_5555_5557, "333333333.33333343"),
            (0xbecb_f647_612f_3696, "-0.0000033333333333333333"),
            (0x4314_3ff3_c1cb_0959, "1424953923781206.2"),
        ] {
            assert_eq!(printed(f64::from_bits(bits)), text, "{bits:#018x}");
            // What is printed reads back as the same double.
            let read = parse_canonical(text.as_bytes(), 64).unwrap();
            assert_eq!(read, Json::number(f64::from_bits(bits)).unwrap(), "{text}");
        }
        assert_eq!(Json::number(f64::NAN), None);
        assert_eq!(Json::number(f64::INFINITY), None);
        assert_eq!(Json::number(f64::NEG_INFINITY), None);
        assert_eq!(printed(1.0), "1");
        assert_eq!(printed(-1.5), "-1.5");
        assert_eq!(printed(100.0), "100");
        assert_eq!(printed(0.1), "0.1");
        assert_eq!(printed(1e-7), "1e-7");
        assert_eq!(printed(123456789012345680000.0), "123456789012345680000");
        assert_eq!(Json::uint(MAX_EXACT).map(|n| print(&n)).as_deref(), Some("9007199254740992"));
        assert_eq!(Json::uint(MAX_EXACT + 1), None);
        assert_eq!(Json::uint(7).unwrap().as_uint(), Some(7));
        assert_eq!(Json::number(1.5).unwrap().as_uint(), None);
    }

    #[test]
    fn a_double_in_full() {
        assert_eq!(exact(1.0), Some(("1".into(), 0)));
        assert_eq!(exact(0.5), Some(("5".into(), -1)));
        assert_eq!(exact(0.375), Some(("375".into(), -1)));
        assert_eq!(exact(1250.0), Some(("125".into(), 3)));
        assert_eq!(exact(1e22), Some(("1".into(), 22)));
        assert_eq!(exact(1_424_953_923_781_206.25), Some(("142495392378120625".into(), 15)));
        assert_eq!(exact(f64::from_bits(0x4340_0000_0000_0000)), Some(("9007199254740992".into(), 15)));
        // 0.1 is no tenth: the double has 55 digits.
        assert_eq!(exact(0.1), None);
        assert_eq!(exact(f64::MAX), None);
        assert_eq!(exact(f64::from_bits(1)), None);
        // Two to the 64 has 20 digits.
        assert_eq!(exact(18_446_744_073_709_551_616.0), None);
        assert_eq!(exact(5e17), Some(("5".into(), 17)));
    }

    // The examples of RFC 8785 sections 3.2.2 and 3.2.3.
    #[test]
    fn strings_and_member_names_print_as_the_standard_says() {
        let text = "\u{20ac}$\u{f}\nA'B\"\\\\\"/";
        assert_eq!(print(&Json::string(text)), "\"\u{20ac}$\\u000f\\nA'B\\\"\\\\\\\\\\\"/\"");
        assert_eq!(print(&Json::string("\u{8}\t\n\u{c}\r\u{1f}\u{7f}")), "\"\\b\\t\\n\\f\\r\\u001f\u{7f}\"");
        // The order is that of UTF-16: U+1F600 is before U+FB33.
        let names = ["\u{20ac}", "\r", "\u{fb33}", "1", "\u{1f600}", "\u{80}", "\u{f6}"];
        let object = Json::object(names.iter().map(|n| (n.to_string(), Json::Null))).unwrap();
        let Json::Object(members) = &object else { unreachable!() };
        let order: Vec<&str> = members.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(order, ["\r", "1", "\u{80}", "\u{f6}", "\u{20ac}", "\u{1f600}", "\u{fb33}"]);
        assert_eq!(Json::object([("a".to_string(), Json::Null), ("a".to_string(), Json::Null)]), None);
        // The whole example of section 3.2.3, read in its layout and printed.
        let input = br#"{
            "numbers": [333333333.33333329, 1E30, 4.50, 2e-3, 0.000000000000000000000000001],
            "string": "\u20ac$\u000F\u000aA'\u0042\u0022\u005c\\\"\/",
            "literals": [null, true, false]
        }"#;
        let value = parse(input, 1 << 10).unwrap();
        assert_eq!(
            print(&value),
            "{\"literals\":[null,true,false],\"numbers\":[333333333.3333333,1e+30,4.5,0.002,1e-27],\"string\":\"\u{20ac}$\\u000f\\nA'B\\\"\\\\\\\\\\\"/\"}"
        );
        assert_eq!(parse_canonical(print(&value).as_bytes(), 1 << 10), Ok(value.clone()));
        assert_eq!(value.get("literals"), Some(&Json::Array(vec![Json::Null, Json::Bool(true), Json::Bool(false)])));
        // A print is canonical whatever order the members were given in.
        let by_hand = Json::Object(vec![("b".into(), Json::Null), ("a".into(), Json::Null)]);
        assert_eq!(print(&by_hand), "{\"a\":null,\"b\":null}");
    }

    #[test]
    fn an_error_names_the_byte_where_the_input_goes_wrong() {
        for (input, what, at) in [
            (&b""[..], "the input ends before a value", 0),
            (b"nul", "not a value", 0),
            (b"[1,]", "not a value", 3),
            (b"[1 2]", "expected `,` or `]`", 3),
            (b"{\"a\":1,\"a\":2}", "a member twice", 7),
            (b"{\"a\" 1}", "expected `:`", 5),
            (b"{a:1}", "expected a member name", 1),
            (b"01", "a number with a leading zero", 0),
            (b"-", "a number needs a digit", 1),
            (b"1.", "a fraction needs a digit", 2),
            (b"1e", "an exponent needs a digit", 2),
            (b"1e999", "a number that no double holds", 0),
            (b"\"a", "the input ends inside a string", 2),
            (b"\"a\nb\"", "a control character in a string", 2),
            (b"\"\\x\"", "not an escape", 1),
            (b"\"\\u12\"", "an escape needs four hex digits", 3),
            (b"\"\\ud800\"", "a surrogate without its pair", 1),
            (b"\"\\udc00\"", "a surrogate without its pair", 1),
            (b"\"\xff\"", "not UTF-8", 1),
            (b"1 2", "bytes after the value", 2),
            (b"null\n", "bytes after the value", 5),
        ] {
            let lenient = matches!(what, "bytes after the value") && input.ends_with(b"\n");
            let error = if lenient { parse_canonical(input, 64) } else { parse(input, 64) };
            let error = match (error, lenient) {
                // A line feed after a value is white space to `parse`; the
                // canonical reader refuses it where it is.
                (Err(e), true) => {
                    assert_eq!((e.what, e.offset), ("not the canonical form of its value", 4));
                    continue;
                }
                (r, _) => r.unwrap_err(),
            };
            assert_eq!((error.what, error.offset), (what, at), "{:?}", String::from_utf8_lossy(input));
            assert!(error.offset <= input.len());
            assert_eq!(error.to_string(), format!("canonical-json: {what} at byte {at}"));
        }
        // Over the limit: nothing is read.
        assert_eq!(parse(b"[1,2,3]", 6), fail("over the size limit", 6));
        // Nested deeper than the parser goes.
        let deep = [vec![b'['; MAX_DEPTH + 2], vec![b']'; MAX_DEPTH + 2]].concat();
        assert_eq!(parse(&deep, 1 << 10).unwrap_err().what, "nested too deep");
        let deepest = [vec![b'['; MAX_DEPTH + 1], vec![b']'; MAX_DEPTH + 1]].concat();
        assert!(parse(&deepest, 1 << 10).is_ok());
    }

    #[test]
    fn only_the_canonical_form_is_canonical() {
        for (input, at) in [
            (&b" 1"[..], 0),
            (b"[1, 2]", 3),
            (b"{\"b\":1,\"a\":2}", 2),
            (b"1.0", 1),
            (b"1e2", 1),
            (b"-0", 0),
            (b"\"\\u0041\"", 1),
            (b"\"\\/\"", 1),
            (b"\"\\u000A\"", 2),
        ] {
            assert!(parse(input, 64).is_ok(), "{:?}", String::from_utf8_lossy(input));
            let error = parse_canonical(input, 64).unwrap_err();
            assert_eq!((error.what, error.offset), ("not the canonical form of its value", at), "{:?}", String::from_utf8_lossy(input));
        }
    }

    #[test]
    fn records_are_lines() {
        let records = vec![
            Json::object([("a".to_string(), Json::uint(1).unwrap())]).unwrap(),
            Json::string("two\nlines"),
            Json::Array(vec![]),
        ];
        let file: String = records.iter().map(print_line).collect();
        assert_eq!(file, "{\"a\":1}\n\"two\\nlines\"\n[]\n");
        assert_eq!(parse_lines(file.as_bytes(), 1 << 10), Ok(records));
        assert_eq!(parse_lines(b"", 0), Ok(vec![]));
        // The last line has no line feed; a line is not canonical; an
        // empty line is no record. Offsets are those of the file.
        assert_eq!(parse_lines(b"1\n2", 64), fail("a record is not followed by a line feed", 3));
        assert_eq!(parse_lines(b"1\n[1, 2]\n", 64), fail("not the canonical form of its value", 5));
        assert_eq!(parse_lines(b"1\n\n", 64), fail("the input ends before a value", 2));
        assert_eq!(parse_lines(b"1\n", 1), fail("over the size limit", 1));
    }
}
