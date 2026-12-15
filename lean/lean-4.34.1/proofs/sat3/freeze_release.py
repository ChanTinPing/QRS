#!/usr/bin/env python3
"""Freeze the single pending endpoint in the assembled source closure.

Requires the separately confirmed Git-blob hash of SATReverseThresholdActual.
The check does not establish that the endpoint was compiled. It verifies that
the provided source tree has precisely the expected source closure.
"""
from argparse import ArgumentParser
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("threshold_blob")
    p.add_argument("index",type=Path)
    p.add_argument("--generated",type=Path)
    a=p.parse_args()
    assert re.fullmatch("[0-9a-f]{40}",a.threshold_blob)
    before=a.index.with_suffix(".frozen-closure")
    if before.exists() or a.index.exists():
        raise SystemExit("choose new index paths")
    before.mkdir(parents=True)
    seen=0
    for src in sorted(HERE.glob("closure-*.tsv")):
        lines=[]
        for line in src.read_text(encoding="utf-8").splitlines():
            if line.startswith("SATReverseThresholdActual\t"):
                fields=line.split("\t")
                if fields[1] not in {"PENDING",a.threshold_blob}:
                    raise SystemExit("final endpoint does not match the frozen source")
                fields[1]=a.threshold_blob
                line="\t".join(fields)
                seen+=1
            lines.append(line)
        (before/src.name).write_text("\n".join(lines)+"\n",encoding="utf-8")
    if seen!=1:
        raise SystemExit("expected exactly one threshold entry")
    cmd=[sys.executable,str(HERE/"verify_export.py"),str(a.source),
                    "--closure",str(before),"--make-index",str(a.index)]
    if a.generated is not None:
        cmd += ["--generated", str(a.generated.resolve())]
    subprocess.run(cmd,check=True)

if __name__=="__main__":
    main()
