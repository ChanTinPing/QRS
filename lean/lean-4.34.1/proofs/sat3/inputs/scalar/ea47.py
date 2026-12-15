#!/usr/bin/env python3
"""Reconstruct the 47 North sign/fee/tail modules, or check a flat export.

Source-only; no Lean invocation, checkout, network, or third-party packages.
All file hashes below are Git blob SHA-1, not filesystem SHA-1. The table is
ordered within this group only. Import edges to other groups (for instance
SATDotRayPrior and SATDotRayPhysical) must be honored by the whole build.

Inputs for an export recipe (relative to research/release-lean/sat):
  m30-lite/ and middle-rays/scalar/ at 945c8f7a5c94f5183b6d7d413cfff7a6fe48ee48
  middle-rays/verify_chord_rays.py at 19df2e662a2f7ded5826de4bb4c9e6b3192fdddd
  middle-rays/packed/NorthRayData.lean from the packed chord producer
  papers/sat3/planting/verify_null_arm.py at the root, as at the first pin.
The reader scripts consume only literal records from the last two Python
inputs. The packed .lean file and all resulting .lean files are checked.

  python3 ea47.py --root EXPORTED_TREE --stage FLAT_SAT
  python3 ea47.py --check FLAT_SAT

The second command needs just the flat .lean files and this script.
"""
import argparse
from hashlib import sha1
from pathlib import Path
import os
import subprocess
import sys
import tempfile

TABLE = """SATDotNorthArms	c78f17eb7c2aeb308f34003ce5fdeb3833ba14dd	middle-rays/scalar
SATDotNorthMinus	bd7b433b5438ddc0da4dab3804b4f70b4b829d4d	middle-rays/scalar
SATDotNorthMinusPack	54813e7eb9d25ec4bcba5a6f532d99334691580d	middle-rays/scalar
SATDotNorthMinusRow	b055e7a769f7c3f0ab71e4bd937e36423895b6fd	generated
SATDotNorthMinusRows0	7f5eaf5ba0c56abf64748f29500c7a52b30976f7	generated
SATDotNorthMinusRows1	0e3c5c925b8039e35266d72aa3deb8fe7cca7adb	generated
SATDotNorthMinusRows7	c18012a14fbc840e9ec3dd2125e0e098a96935bd	generated
SATDotNorthMinusRows13	c9dbcbe872da46cb71119808bff3b677f8111c8a	generated
SATDotNorthMinusRows19	d71032b613989de362b42cc5944f57f24b9dba62	generated
SATDotNorthMinusRows25	3a3cb579848b609cd73be995316b0b8bcf64d917	generated
SATDotNorthMinusRows31	c6b562d8098e6c5566cbc38a26c7ec0b1b3eabe2	generated
SATDotNorthMinusRows37	3c7fe03d968374991ff6c9fe997712551ea3a045	generated
SATDotNorthMinusRows43	405df9650e7b1795415f03c7a0851ddd765bcf7c	generated
SATDotNorthMinusRows49	f9fa3a2dde1a4b178ff21068cf492c80f0b73278	generated
SATDotNorthMinusRows55	86e8365bfdd08503182d6a36c3b6966f59dcca54	generated
SATDotNorthMinusRows61	7abbcda60e6f8f3d3eed7593b44ca5f1f97c1f14	generated
SATDotNorthMinusActual	4ea150b3b5c0e99cc1aa4b99fe773fb066399f0a	generated
SATDotNorthSignedCone	d3c4f94ad341c08077c3d5944423517e00ac0ee2	m30-lite
SATDotNorthSignedScore	741bbe2d9dfcba4a20f1ae548167b652a6925d07	m30-lite
SATDotNorthSignedPieces	97c55a2d81e0249556fd88d8a5b76e33f12888c3	m30-lite
SATDotNorthSignedRows	c7458fad6def80f62470c2de0569c890a9daae2a	m30-lite
SATDotNorthSignedWindow	0a8eed63dbe4d6caca7ff66f487a49bc686010ec	m30-lite
SATDotNorthSignedInteger	3c8a96a2a69067ce60944a0aa712636c131029c4	m30-lite
SATDotNorthSignedCheck	57964d3b3d3f5e496d7c8d566615d7aef255e3cd	m30-lite
SATDotNorthSignedScalar	b08f93e493a07e861285a6b97c36c72a66539b0c	m30-lite
SATDotNorthScalarBatch	ed5080211420865f423c969b46f865a59e642399	middle-rays/scalar
SATDotNorthScalarBand0	d9559a100334a9aade745e964904c26b8a2c0f79	generated
SATDotNorthScalarBand1	db12a13ced718a74f03b278f0267b2ffe6ee1348	generated
SATDotNorthScalarBand2	76f3ebabbeeae3618471ef70ebcae14aef917a5e	generated
SATDotNorthScalarBand3	cd5ac5363ff67abc868e023d0b720a4e844af625	generated
SATDotNorthScalarBand4	c82e643583072a409746dc9b3b382550f16fb14d	generated
SATDotNorthScalarBand5	cc2a6443d18d6ef15433071d3d8ef969b70ef208	generated
SATDotNorthScalarBand6	9eef67b361e28c443222ccdc3a739d9a14e77a2e	generated
SATDotNorthScalarBand7	1e6b36de39e6e569f6000493b7a1435ecf7ecf1b	generated
SATDotNorthScalarAll	799dda80038d57f0ecc2b26905f4e283a11e7d79	middle-rays/scalar
SATDotNorthScalarActual	2c29de6f8396d89e4b9650e5589a452f052eeeea	middle-rays/scalar
SATDotNorthMinusPerspective	15bcd7634d995152dae33944849a57b5d6d3fbb7	middle-rays/scalar
SATDotNorthMinusJensen	9d21585bd5a24b8d987d0a0568616704744a3ba5	middle-rays/scalar
SATDotNorthMinusPrior	e5988af58aa28566e2e9439e1689ef18603ace8b	middle-rays/scalar
SATDotNorthMinusGain	13343ef8e92d358468e128b611d436e90d889b00	middle-rays/scalar
SATDotNorthMinusCost	7373322f260e16eafdb3d9b1644c8bd9c847a5c1	middle-rays/scalar
SATDotNorthMinusMoments	31726dac1e04957758d2b4a4f1df15b7b6ad1617	middle-rays/scalar
SATDotNorthMinusLong	caa0dcb7be7c9f21dae9c3051fd278a7d9d6cf19	middle-rays/scalar
SATDotNorthMinusBounds	18041671c5d0278029b80ca43212ac08ce3256c9	middle-rays/scalar
SATDotNorthMinusSeries	5ae7ce3537faa30a5df514cdc3d27b6074822850	middle-rays/scalar
SATDotNorthMinusMixed	d5a172200ebdb14d96141ecbdd1b9c93f33eeaa5	middle-rays/scalar
SATDotNorthMinusRead	cf8a1da491598ffa28fad8b9af5878b073043398	middle-rays/scalar"""
SCRIPTS = {"compile_rays.py":"1f6904e9a01b4d826c033ce10b64f045b8b50a5d","integer_rays.py":"4cab60481b747911ebbc9db24dc2e769e81cd7b4","minus_packets.py":"f430c63d72fb6fd3c414098c5508323ef21232ca"}
RAY = '37fbf252aaaff464f33bf44b69f298b6d68ae049'

def records():
    return [tuple(line.split('\t')) for line in TABLE.splitlines()]

def checked(path, expected):
    data = path.read_bytes()
    digest = sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()
    if digest != expected:
        raise SystemExit(f'{path}: got {digest}, expected {expected}')
    return data

def audit(dst):
    rows = records()
    if len(rows) != 47 or len({n for n, _, _ in rows}) != 47:
        raise SystemExit('Expected 47 distinct modules')
    for n, h, _ in rows:
        checked(dst / (n+'.lean'), h)
    print('47 North source blobs verified (no Lean compilation).')

def stage(root, dst, packed, chord, arm):
    sat = root/'research/release-lean/sat'
    scalar = sat/'middle-rays/scalar'
    packed = packed or sat/'middle-rays/packed/NorthRayData.lean'
    chord = chord or sat/'middle-rays/verify_chord_rays.py'
    arm = arm or root/'papers/sat3/planting/verify_null_arm.py'
    checked(packed, RAY)
    with tempfile.TemporaryDirectory(prefix='north47-') as tmp:
        tmp = Path(tmp)
        for name, h in SCRIPTS.items():
            (tmp/name).write_bytes(checked(scalar/name, h))
        env = {**os.environ, 'PYTHONUTF8':'1', 'PYTHONNOUSERSITE':'1'}
        env.pop('PYTHONPATH', None)
        for args in [('minus_packets.py', arm), ('compile_rays.py', chord, packed)]:
            subprocess.run([sys.executable, '-B', *map(str, args)], cwd=tmp,
                           env=env, check=True)
        if os.linesep != '\n':
            for p in tmp.glob('*.lean'):
                p.write_bytes(p.read_bytes().replace(b'\r\n', b'\n'))
        for n,h,folder in records():
            if folder != 'generated':
                name = n+'.lean'
                (tmp/name).write_bytes(checked(sat/folder/name,h))
        audit(tmp)
        dst.mkdir(parents=True, exist_ok=True)
        # Never replace another owner's variant or silently change an input.
        for n,h,_ in records():
            p = dst/(n+'.lean')
            if p.exists():
                checked(p,h)
        count = 0
        for n,h,_ in records():
            p = dst/(n+'.lean')
            if not p.exists():
                with p.open('xb') as f:
                    f.write(checked(tmp/p.name,h))
                count += 1
        print(f'Installed {count} new sources; existing identical files kept.')
    audit(dst)

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument('--stage', type=Path, metavar='FLAT_SAT')
    mode.add_argument('--check', type=Path, metavar='FLAT_SAT')
    ap.add_argument('--root', type=Path, default=Path('.'))
    for opt in ('packed', 'chord', 'arm'):
        ap.add_argument('--'+opt, type=lambda p: Path(p).resolve())
    args = ap.parse_args()
    if args.check is not None:
        audit(args.check)
    else:
        stage(args.root.resolve(), args.stage.resolve(), args.packed, args.chord, args.arm)

if __name__ == '__main__':
    main()
