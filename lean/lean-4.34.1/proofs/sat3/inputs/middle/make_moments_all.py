"""Build the small signed moment inputs for the middle-ray kernel.
No matrix elements are used for row production. The checked table is 
regenerated from the 62 arm atoms alone.
"""
import ast
from pathlib import Path
import sys
from math import comb
from time import process_time as cpu

E=10**22
D=124
P=832
U=1<<P
gridbits=368
bias=1<<(gridbits+1)
lane=640

def loadarms(root):
    tree=ast.parse((Path(root)/'papers/sat3/planting/verify_null_arm.py').read_text())
    arms=next(ast.literal_eval(x.value) for x in tree.body if isinstance(x,ast.Assign)
          and getattr(x.targets[0],'id',None)=='armraw')
    assert len(arms)==62 and all(0<a<=E and 0<w<=E for a,w in arms)
    assert sum(w for a,w in arms)==E
    return arms

def base(arms):
    table=[[0]*(D+1) for _ in range(D+1)]
    nbase=[0]*(2*D+1)
    for a,wa in arms:
        row=[0]*(2*D+1)
        for b,wb in arms:
            value=wa*wb*U//(E*E)
            vn=(E-b)*a
            den=(E-b)*a+E*b
            for j in range(2*D+1):
                row[j]+=value
                value=value*vn//den
        for j in range(2*D+1):nbase[j]+=row[j]
        for i in range(D+1):
            for j in range(D+1):table[i][j]+=row[j]
            row=[max(0,x-y)*(E-a)//E for x,y in zip(row,row[1:])]
    assert nbase[:D+1]==table[0]
    return table,nbase

def moments(arms):
    p,n=base(arms)
    plus=[]
    minus=[]
    for k in range(D+1):
        plus.append(p)
        minus.append(n)
        p=[[max(0,a-b-c+d) for a,b,c,d in zip(row,row[1:],nxt,nxt[1:])]
           for row,nxt in zip(p,p[1:])]
        n=[b-a for a,b in zip(n,n[1:])]
    return plus,minus

def f(plus,minus,S,T,k,kind='both'):
    if k>T:return 0
    a=plus[k+2][S-k][T-k]
    b=minus[k+2][S+T-k+2]
    z=a+b if kind=='both' else a
    res=(z>>(P-gridbits))+2+bias
    assert 0<=res<2**372
    return res

def packed(plus,minus,S,T,kind='both'):
    z=0
    for k in range(S+1):
        z=(z<<lane)+f(plus,minus,S,T,k,kind)
    return z

def raw(z):
    assert z>=0
    import struct
    return 'raw64 "'+''.join(f'{h:016x}' for h, in struct.iter_unpack('<Q',z.to_bytes(((z.bit_length()+63)//64)*8,'little')))+'"'

def bins(s,r,off=0):
    xs=[comb(s+off,h+off)*comb(r,h) for h in range(min(s,r)+1)]
    return sum(x<<(lane*h) for h,x in enumerate(xs)),sum(xs)


def zrow(plus,minus,S):
    out=['import NorthBytes','set_option maxRecDepth 12000','set_option maxHeartbeats 0','namespace RayMom']
    for T in range(121):
        out.append(f'def v{S}_{T} : Nat := '+raw(packed(plus,minus,S,T)))
    out.append(f'def row{S} : Array Nat := #['+', '.join(f'v{S}_{T}' for T in range(121))+']')
    out.append(f'def z{S} (T : Nat) : Nat := row{S}[T]?.getD 0')
    out.append('end RayMom')
    Path(f'RayMom{S}.lean').write_text('\n'.join(out))

if __name__=='__main__':
    plus,minus=moments(loadarms(sys.argv[1]))
    print('moments',cpu(),flush=True)
    for arg in sys.argv[2:]:
        zrow(plus,minus,int(arg))
    if sys.argv[2:]==[str(i) for i in range(121)]:
        defs=[f'import RayMom{S}' for S in range(121)]+['set_option maxRecDepth 12000','set_option maxHeartbeats 0','namespace RayMom']
        defs.append('def rows : Array (Array Nat) := #['+', '.join(f'row{S}' for S in range(121))+']')
        defs.append('def z (S T : Nat) : Nat := ((rows[S]?.getD #[])[T]?).getD 0')
        defs.append('end RayMom')
        Path('RayMomAll.lean').write_text('\n'.join(defs))
    print('done',cpu(),flush=True)