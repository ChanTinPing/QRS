"""Generate kernel certificates from NorthRayData.lean and verify_chord_rays.py.
Uses only the explicit raw anchors and PLAN literals from the latter file.
No matrix kernels, external evaluator, floating point, or trusted equality."""
from pathlib import Path
from math import comb
import re, ast, sys
from integer_rays import packet, Y
import json
def pack(z):
    a,xs,ys=z
    ans=a[-4]+2**95+(a[-3]<<96)+(a[-2]<<192)+(a[-1]<<232)
    assert 0<=a[-4]+2**95<2**96 and 0<=a[-3]<2**96 and 0<=a[-2]<2**40 and 0<=a[-1]<256
    for j,(x,y) in enumerate(zip(xs,ys)):
        assert 0<=x<2**40 and 0<=y<2**40
        ans+=(x+(y<<40))<<(240+j*80)
    return ans

def read_meta(path):
    data={node.targets[0].id:ast.literal_eval(node.value)
          for node in ast.parse(Path(path).read_text()).body
          if isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Name)
          and node.targets[0].id in ('raw','PLAN')}
    return data['raw'],data['PLAN']
def inputs(raw,plan,index):
    def anchored(k):
        a,l,h=max(x for x in raw if x[0]<=k)
        b,u,v=min(x for x in raw if x[0]>=k)
        if a==b:return 100*l,100*h
        return 100*u,100*(h-(h-v)*(k-a)//(b-a))
    s,t=divmod(index,26);s+=2
    a,b,j=plan
    ld,n=anchored(s+t)
    cap=min(b*10**7,anchored(t+1)[1],361*10**9 if s>=5 else 3801*10**8 if s>=3 else 393*10**9)
    lo=((a*10**7)**2-n*n)//Y if index==0 else 0
    hi=-((ld*ld-cap**2)//Y)
    price=100*j*(10**18*comb(2*(s-1),s-1)*comb(2*t,t)//(2*s*4**(s-1+t)))
    return n,s*(s-1),price,lo,hi
def unpack(data,band):
    text=data.split(f'namespace Band{band}\n')[1].split(f'end Band{band}')[0]
    cols={}
    for field,raw in re.findall(r'def (\w+) : ℕ := raw64 "(\w+)"',text):
        x=bytes.fromhex(raw)
        b=len(x)//2496
        assert b in (8,16) and len(x)==2496*b
        cols[field]=[int.from_bytes(block[8:]+block[:8],'big',signed=True)
                      for block in [x[i:i+b] for i in range(0,len(x),b)]][::-1]
    return cols
def produce(raw,plan,data,k):
    cols=unpack(data,k)
    a,b,j=plan
    entries=[];cost=[];depth=[]
    for i in range(2496):
        n,v,price,lo,hi=inputs(raw,plan,i)
        t,p,r,row,tot,dif=(cols[key][i] for key in ['t','p','m','row','tot','dif'])
        f,e,m,pts,xs=packet(n,v,price,row,tot,dif,t,lo,hi,p,r)
        entries.append(str(pack(([f,e,m,len(pts)-2],pts,xs))))
        cost.append(f+e)
        depth.append(len(pts)-1)
    print(k,'bill',sum(cost),'segments',sum(depth),'max',max(depth),flush=True)
    hdr=f'''import SATDotNorthScalarBatch
set_option maxRecDepth 12000
set_option maxHeartbeats 0
namespace NorthCert.Scalar.Band{k}
open NorthCert
def window : Response.SATSign.Middle.NorthFinite.RayBand := (({a},{b}),{j})
'''
    lines=[hdr]
    step=64
    def emit(i,j):
        tag=f'b{i}_{j}'
        if j-i<=step:
            val='['+',\n'.join(entries[i:j])+']'
            proof='⟨by decide +kernel,by decide +kernel,by decide +kernel⟩'
        else:
            m=(i+j)//2
            left,right=emit(i,m),emit(m,j)
            val=f'{left} ++ {right}'
            proof=f'merge {left}ok {right}ok'
        lines.append(f'def {tag} : List ℕ := {val}')
        lines.append(f'theorem {tag}ok : Receipt window NorthCert.Band{k}.data {tag} {i} {j-i} ({sum(cost[i:j])}) := {proof}')
        return tag
    tag=emit(0,len(entries))
    lines.append(f'#print axioms {tag}ok\nend NorthCert.Scalar.Band{k}')
    out=Path(f'SATDotNorthScalarBand{k}.lean')
    out.write_text('\n'.join(lines)+'\n')
if __name__=='__main__':
    raw,plan=read_meta(sys.argv[1])
    data=Path(sys.argv[2]).read_text()
    for k in reversed(range(8)):produce(raw,plan[k],data,k)

