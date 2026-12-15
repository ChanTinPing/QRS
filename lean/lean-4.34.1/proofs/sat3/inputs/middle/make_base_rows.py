"""Emit Lean check records for the imported two-arm conditional moments.

The expected values are only witnesses. The Lean checker reads the 62
source rows again and recomputes their complete triangular recurrence.
"""
from pathlib import Path
import sys
from make_moments_all import E,U,D,loadarms,raw

def block(arms,first,last,name):
    rows=[0]*(D+1)
    vv=[]
    seeds=[]
    for x in range(first,last):
        a,wa=arms[x]
        row=[0]*427
        for b,wb in arms:
            value=wa*wb*U//(E*E)
            vn=(E-b)*a
            den=(E-b)*a+E*b
            for j in range(427):
                row[j]+=value
                value=value*vn//den
        seeds.append(f'def seed{x} : ℕ := '+raw(sum(t<<(896*j) for j,t in enumerate(row))))
        for i in range(D+1):
            rows[i]+=sum(t<<(896*j) for j,t in enumerate(row))
            row=[max(0,t-z)*(E-a)//E for t,z in zip(row[:248-i],row[1:])]
        vv.append(f'({E-a},seed{x})')
    out=['import SATDotRayTickets']
    out+=['set_option maxRecDepth 60000','set_option maxHeartbeats 0',
         'namespace Response.SATSign.Middle.NorthFinite.RayMoment',
         'open Arms', 'namespace '+name,
         *seeds,
         'def inputs : Inputs := ['+', '.join(vv)+']',
         'def table : List ℕ := ['+',\n'.join(raw(r) for r in rows)+']',
         'theorem held : Values inputs table := by',
         '  apply testYield <;> decide +kernel',
         '#print axioms held',
         'end '+name,
         'end Response.SATSign.Middle.NorthFinite.RayMoment']
    Path('SATDotRay'+name+'.lean').write_text('\n'.join(out)+'\n')

if __name__=='__main__':
    arms=loadarms(sys.argv[1])
    first,last=int(sys.argv[2]),int(sys.argv[3])
    block(arms,first,last,f'Base{first}')
