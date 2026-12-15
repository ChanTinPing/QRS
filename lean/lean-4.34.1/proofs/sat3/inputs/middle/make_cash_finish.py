"""Join the two packed tariff evaluations after replaying all 62 strips in Lean."""
from pathlib import Path
import re

for high in [False, True]:
    p='High' if high else ''
    ns='HiRow' if high else 'Row'
    a='h' if high else ''
    stem='SATDotRay'+p+'Cash'
    parts=[Path(stem+str(i)+'.lean') for i in range(62)]
    def read(path):
        hx=re.search('raw64 "([0-9a-f]+)"',path.read_text()).group(1)
        return int(''.join(reversed([hx[i:i+16] for i in range(0,len(hx),16)])),16)
    def raw(z):
        return ''.join(f'{z >> offset & ((1<<64)-1):016x}' for offset in range(0,z.bit_length(),64))
    z=sum(map(read,parts))
    ls=['import '+x.stem for x in parts]+[
        'import Mathlib.Tactic.FinCases',
        'namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.PackBill',
        'open Pack',
        'set_option maxHeartbeats 0', 'set_option maxRecDepth 80000',
        f'def {a}showcase : List ℕ := ['+', '.join(ns+str(i)+'.value' for i in range(62))+']',
        f'def {a}item (i : Fin 62) : ℕ := {a}showcase.get ⟨i.val, i.isLt⟩',
        f'theorem {a}recorded : (fun i => {a}strip i 62) = {a}item := by',
        '  funext i','  fin_cases i']+[
        '  · exact '+ns+str(i)+'.checked' for i in range(62)]+[
        f'def {a}cash : ℕ := raw64 "{raw(z)}"',
        f'theorem {a}finish : (∑ i, {a}pack{"et" if not high else ""} i) = {a}cash := by',
        f'  rw [{a}strip_eq,{a}recorded]','  decide +kernel',
        f'#print axioms {a}finish',
        'end Response.SATSign.Middle.NorthFinite.Atom.Markov.PackBill']
    Path(stem+'All.lean').write_text('\n'.join(ls)+'\n')
