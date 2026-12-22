"""Reproduce the self-contained Lean certificates after prepare.py.

Check the original independent source pins and round-trip every compressed
word. Only numeric spelling, headers and trailing blank lines change. Lean
checks every proof against the same numbers.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
from pathlib import Path
import re
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "scripts"))
from port_lean_modules import port

MASK = (1 << 64) - 1
RAW = re.compile(rb'raw64 "([0-9a-f]+)"')
PACKED = re.compile(rb'packed64 "([A-Za-z0-9_-]+)"')
URL = bytes.maketrans(b"+/", b"-_")


def encode_words(raw: bytes) -> bytes:
    """First word least significant. Each isolated word is big-endian."""
    if not raw or len(raw) % 8:
        raise ValueError("empty or partial word")
    out = bytearray()
    for (word,) in struct.iter_unpack(">Q", raw):
        complement = word >= 1 << 63
        n = MASK - word if complement else word
        digits = base64.b64encode(n.to_bytes(9, "big")).lstrip(b"A")
        out.append((97 if complement else 65) + len(digits))
        out.extend(digits)
    return bytes(out).translate(URL)


def decode_words(data: bytes) -> bytes:
    """Inverse of the spelling consumed by NorthBytes.compactWords."""
    if not re.fullmatch(rb"[A-Za-z0-9_-]+", data):
        raise ValueError("empty literal or invalid alphabet")
    out = bytearray()
    pos = 0
    data = data.translate(bytes.maketrans(b"-_", b"+/"))
    while pos < len(data):
        code = data[pos]
        complement = code >= 97
        width = code - (97 if complement else 65)
        pos += 1
        if not 0 <= width <= 11 or pos + width > len(data):
            raise ValueError("invalid or truncated word")
        digits = data[pos:pos + width]
        pos += width
        if digits.startswith(b"A"):
            raise ValueError("noncanonical leading zero")
        value = int.from_bytes(base64.b64decode(digits.rjust(12, b"A"), validate=True), "big")
        if value >= 1 << 63:
            raise ValueError("word out of range")
        out.extend((MASK - value if complement else value).to_bytes(8, "big"))
    return bytes(out)


def compress(source: bytes) -> bytes:
    def encode(m):
        return b'packed64 "' + encode_words(bytes.fromhex(m[1].decode("ascii"))) + b'"'

    def decode(m):
        return b'raw64 "' + decode_words(m[1]).hex().encode("ascii") + b'"'

    if b"packed64" in source or source.count(b"raw64") != len(RAW.findall(source)):
        raise ValueError("unexpected numeric literal syntax")
    compact = RAW.sub(encode, source)
    if PACKED.sub(decode, compact) != source:
        raise ValueError("numeric round trip changed the certificate")
    return compact


def pins():
    result = {}
    for line in (HERE / "generated-sources.tsv").read_text("utf-8").splitlines():
        if not line or line.startswith("#"):
            continue
        name, blob, lane = line.split("\t")
        if name in result or not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", name):
            raise ValueError(f"bad or duplicate module name: {name}")
        result[name] = (blob, lane)
    if len(result) != 625:
        raise ValueError("incomplete certificate inventory")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="fresh output of prepare.py")
    parser.add_argument("--output", type=Path, help="new directory; default checks the committed files")
    args = parser.parse_args()
    target = args.output or HERE / "certificates"
    if args.output:
        target.mkdir(exist_ok=False)
    expected = {Path(*name.split(".")).with_suffix(".lean"): value for name, value in pins().items()}
    if set(p.relative_to(args.source) for p in args.source.rglob("*.lean")) != expected.keys():
        raise SystemExit("missing or unexpected generated source")
    before = after = words = 0
    for rel, (blob, _) in sorted(expected.items(), key=lambda item: item[0].as_posix()):
        raw = (args.source / rel).read_bytes()
        if hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest() != blob:
            raise SystemExit(f"generated source hash mismatch: {rel}")
        compact = port(compress(raw))
        if compact.endswith(b"\n\n"):
            compact = compact.rstrip(b"\n") + b"\n"
        dest = target / rel
        if args.output:
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as f:
                f.write(compact)
        elif dest.is_symlink() or dest.read_bytes() != compact:
            raise SystemExit(f"compact certificate mismatch: {rel}")
        before += len(raw)
        after += len(compact)
        words += sum(len(m[1]) // 16 for m in RAW.finditer(raw))
    if set(p.relative_to(target) for p in target.rglob("*.lean")) != expected.keys():
        raise SystemExit("missing or unexpected compact certificate")
    print(f"Verified {len(expected)} certificates, {words} 64-bit words, {before} -> {after} bytes.")


if __name__ == "__main__":
    main()
