"""Exercise both sides of the packed64 encoding. Run under lake env."""
from pathlib import Path
import random
import struct
import subprocess
import unittest

from pack_certificates import MASK, compress, decode_words, encode_words


def samples():
    yield [0]
    yield [MASK]
    yield [1, 0, 2, MASK, 0]
    yield [0, 1, 62, 63, 64, 65, MASK - 1, MASK, 1 << 63, (1 << 63) - 1]
    yield [(1 << k) + delta for k in range(64) for delta in (-1, 0, 1)]
    rng = random.Random(4371)
    for length in [2, 3, 17, 64, 103]:
        yield [rng.getrandbits(64) for _ in range(length)]


def binary(words):
    return struct.pack(f">{len(words)}Q", *words)


INVALID = [b"", b"B", b"M", b"m", b"BA", b"bA", b"CBAA!", b"B+", b"C-/", b"LIAAAAAAAAAA"]


class TestCertificates(unittest.TestCase):
    def test_spelling(self):
        self.assertEqual(encode_words(binary([0, MASK, 1, MASK - 1, 62, 63, 64])), b"AaBBbBB-B_CBA")
        for words in samples():
            raw = binary(words)
            self.assertEqual(decode_words(encode_words(raw)), raw)
            self.assertEqual(compress(b'raw64 "' + raw.hex().encode() + b'"'),
                             b'packed64 "' + encode_words(raw) + b'"')

    def test_malformed(self):
        for text in INVALID:
            with self.assertRaises(ValueError, msg=text):
                decode_words(text)
        for raw in [b"", b"\0", bytes(7), bytes(9)]:
            with self.assertRaises(ValueError):
                encode_words(raw)
        for text in [b'packed64 "A"', b'raw64 ""', b'raw64 "?"', b'raw64 "ad"']:
            with self.assertRaises(ValueError):
                compress(text)

    def test_lean_literals(self):
        # Kernel conversion compares the two elaborated numbers. Include an
        # independent numeric value for the low-word-first convention.
        src = ["import NorthBytes", "open NorthBytes",
               'example : packed64 "BBCBA" = 1180591620717411303425 := rfl']
        for words in samples():
            raw = binary(words)
            src.append(f'example : packed64 "{encode_words(raw).decode()}" = raw64 "{raw.hex()}" := rfl')
        for text in INVALID:
            src.append(f'#guard (compactWords "{text.decode()}").isNone')
        proc = subprocess.run(["lean", "--stdin"], cwd=Path(__file__).resolve().parents[4],
                              input=("\n".join(src) + "\n").encode(), stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        self.assertEqual(proc.returncode, 0, proc.stdout.decode(errors="replace")[:2000])


if __name__ == "__main__":
    unittest.main()
