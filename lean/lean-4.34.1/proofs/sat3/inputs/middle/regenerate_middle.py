"""Generate the middle-window Lean inputs from SATDotNorthArms.lean alone.

  python3 regenerate_middle.py path/to/SATDotNorthArms.lean new-output-directory

Run in a fresh directory. No NumPy, external paper files, network,
git history, or pre-existing matrix is required. The 121-row RayMom
view itself comes from the companion packed IQ bundle.
"""
from hashlib import sha256
import os
from pathlib import Path
import re
import runpy
import sys

import graft
import make_condition_packets as packets
import make_moments_all as moments
import make_base_rows
import make_zchecks
import middle_cash_rows


def main(source, dest):
    directory = Path(__file__).resolve().parent
    body = Path(source).read_text(encoding='utf-8').split('def rows :',1)[1].split(']',1)[0]
    arms = [(int(a), int(w)) for a,w in re.findall(r'\((\d+),\s*(\d+)\)',body)]
    assert len(arms)==62 and sum(w for _,w in arms)==moments.E
    assert all(0<a<=moments.E and 0<w<=moments.E for a,w in arms)
    out = Path(dest)
    out.mkdir(exist_ok=True, parents=True)
    if any(out.iterdir()):
        raise ValueError("destination must be empty")
    os.chdir(out)
    plus, neg = moments.moments(arms)
    packets.emitn(neg)
    for k in range(0,125,12):
        packets.emitp(plus,k,min(k+12,125))
    packets.emitall(12)
    for k in range(0,62,2):
        make_base_rows.block(arms,k,k+2,f'Base{k}')
    graft.pieces()
    graft.partial()
    graft.complete()
    for k in range(121):
        make_zchecks.ztest(k, 24 if k<40 else 12)
    make_zchecks.zfinish()
    middle_cash_rows.generate(arms)
    for module in ('make_cash_finish.py','make_diag.py'):
        runpy.run_path(str(directory / module),run_name='__main__')
    checks=directory/'generated-middle.sha256'
    for row in checks.read_text(encoding='utf-8').splitlines():
        expected, name = row.split()
        actual = sha256(Path(name).read_bytes().replace(b'\r\n',b'\n').rstrip()).hexdigest()
        if actual != expected:
            raise ValueError(f'generated input mismatch: {name}')
    print(f'Generated {len(list(Path(".").glob("*.lean")))} middle inputs.')


if __name__=='__main__':
    main(*sys.argv[1:])
