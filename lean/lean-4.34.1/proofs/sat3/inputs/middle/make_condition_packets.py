"""Regenerate raw witnesses for verification by SATDotRayPackets.lean.
No hashes or external arithmetic become trusted inputs.
"""
import sys
from pathlib import Path
from make_moments_all import moments,loadarms,raw

hdr=['set_option maxRecDepth 40000','set_option maxHeartbeats 0',
     'namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated']
tail=['end Response.SATSign.Middle.NorthFinite.RayMoment.Generated']

def out(name,ls):
    Path('SATDotRay'+name+'.lean').write_text('\n'.join(ls)+'\n')

def lit(row):
    assert all(0<=x<1<<850 for x in row)
    return raw(sum(x<<(896*j) for j,x in enumerate(row)))

def emitn(neg):
    v=neg[0]
    ns=[]
    while v:
        ns.append(lit(v))
        v=[x-y for x,y in zip(v,v[1:])]
    out('N',['import SATDotRayPackets']+hdr+[
        'def negatives : Array ℕ := #['+',\n'.join(ns)+']',
        'def W (k : ℕ) := negatives[k]?.getD 0',
        'theorem goodN : ntestAll W := by decide +kernel',
        '#print axioms goodN']+tail)

def emitp(plus,a,b):
    lines=['import SATDotRayPackets']+hdr
    for k in range(a,b):
        lines+=['def p'+str(k)+' : Array ℕ := #['+',\n'.join(lit(row) for row in plus[k])+']']
    out('P'+str(a),lines+tail)

def emitall(stride=12):
    lines=['import SATDotRayP'+str(k) for k in range(0,125,stride)]+hdr+[
        'def positives : Array (Array ℕ) := #['+', '.join('p'+str(k) for k in range(125))+']',
        'def V (k i : ℕ) := ((positives[k]?.getD #[])[i]?).getD 0',
        'def testFrom (a b : ℕ) := (List.range (b-a)).all fun k => ptestRow V (a+k)']
    out('V',lines+tail)
    for k in range(0,124,stride):
        out('PTest'+str(k),['import SATDotRayV']+hdr+[
         f'theorem goodP{k} : testFrom {k} {min(124,k+stride)} := by decide +kernel',
         f'#print axioms goodP{k}']+tail)

if __name__=='__main__':
    plus,neg=moments(loadarms(sys.argv[1]))
    stride=12
    emitn(neg)
    for k in range(0,125,stride):
        emitp(plus,k,min(k+stride,125))
    emitall(stride)
