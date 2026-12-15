"""Exact secondary replay of South XXIX and XXX §1 only.
Python 3.10+ with assertions; NumPy signed 64-bit integer arrays.
Reads the original decimal probes unchanged. No floating-point operations,
no FLINT import and no call to the original cap verification routines.
"""
from ast import parse, literal_eval, Assign, Name
from bisect import bisect_left
from fractions import Fraction as F
from json import loads
from math import prod, isqrt, factorial
from pathlib import Path
import numpy as np

HERE=Path(__file__).resolve().parent
def table():
    for n in parse((HERE/"verify_null_arm.py").read_text(encoding="utf-8")).body:
        if isinstance(n,Assign) and len(n.targets)==1 and isinstance(n.targets[0],Name) and n.targets[0].id=="raw":
            return literal_eval(n.value)
    raise ValueError("missing selected-law table")

def ceildiv(a,b):
    return -((-a)//b)
def rootsup(a,b):
    assert a>=0 and b>0
    return isqrt((a-1)//b)+1 if a else 0

def moments(raw):
    assert len(raw)==72 and raw[-1][0]==1593
    assert all(0<l<=u<10**10 for _,l,u in raw)
    o=[0]+[k for k,_,_ in raw]
    assert all(i<j for i,j in zip(o,o[1:]))
    low=[F(1)]+[F(l,10**10) for _,l,_ in raw]
    high=[F(1)]+[F(u,10**10) for _,_,u in raw]
    # The sixth derivative estimate in XXVII, with a rational lower bound on e.
    E=F(2718,1000)
    assert E<sum(F(1,factorial(j)) for j in range(7))
    l,u=[F(1)],[F(1)]
    for n in range(1,1594):
        j=bisect_left(o,n)
        if o[j]==n:
            l.append(low[j]);u.append(high[j])
            continue
        i=min(j-3,len(o)-6)
        assert i>=1
        J=range(i,i+6)
        r=bisect_left(o,o[i]//4+1)-1
        rem=abs(prod(n-o[t] for t in J))*high[r]*(6/(E*(o[i]-o[r])))**6/factorial(6)
        mn,mx=-rem,rem
        for k in J:
            a=prod(F(n-o[t],o[k]-o[t]) for t in J if k!=t)
            mn+=min(a*low[k],a*high[k])
            mx+=max(a*low[k],a*high[k])
        l.append(mn);u.append(mx)
    assert min(l)>0
    R=10**19
    L=[int(a*R) for a in l];U=[-int((-a*R)//1) for a in u]
    assert min(L)>0 and sum(L[1:])<4*R
    b=R;v=0
    for i,m in enumerate(U[1:]):
        v+=b*m*m
        b=ceildiv(b*(2*i+1),2*i+2)
    v+=b*U[-1]*(4*R-sum(L[1:]))
    assert F(v,2*R**3)<F(127281,10**6)
    print("prior V upper in 1e-12 units:",ceildiv(v*10**12,2*R**3),flush=True)
    return L,U,R

C=10**14;W=10**12;A=10**10
NX,NP=2048,512
X,P=NX**2,NP**4
FA,FB=1<<26,1<<28
U=FA*FB
SL=U//P
assert P%X==0 and U==SL*P
I=np.int64
def grid(n,j):
    v=[n**j-i**j for i in range(n,-1,-1)]
    return [(z,l+r) for l,r in zip(v,v[1:]) for z in (l,r)]
gx,gp=grid(NX,2),grid(NP,4)

def pa(p,m,q):
    # p/P is the corner, m/(2P) the midpoint, q/C the probe ordinate.
    L=2*P*C; r=L-m*q; h=(2*p-m)*q
    assert r>0 and abs(h)<=r and 2*r-h>0
    k=rootsup((FA*(2*r-h))**2*L,r)
    return ((L+r-h)*FA-k)//(2*L)

def xb(x,m,y,w,b):
    # Includes the probe mass and 2b.
    L=2*X*C;r=L-m*y; h=(2*x-m)*y
    assert r>0 and 2*r+h>0
    k=FB*b*w*(2*r+h)
    return isqrt(k*k*L//((A*W)**2*r**3))

def penalty(probe):
    # Upper bound on G(tau,tau); take both square roots downward.
    R=10**24;sm=0
    for x,p,w in probe:
        for y,q,b in probe:
            sm+=ceildiv(R*w*b*(C-isqrt(C*C-p*q))**2,2*C*W**2*isqrt(C*C-x*y))
    return F(sm,R)

def bounds(x,k):
    # x in [0,2X], enclose (x/(2X))**k in units 1/R0.
    a=b=x*(R0//(2*X));l=h=R0
    while k:
        if k&1:
            l=l*a//R0;h=ceildiv(h*b,R0)
        a=a*a//R0;b=ceildiv(b*b,R0);k//=2
    return l,h
R0=1<<86
def strip_D(x,m,poly):
    v=0
    for k,r in poly:
        if k==0:
            v+=r*R0*(2*X)
        elif r<0:
            v+=r*bounds(2*x,k)[1]*(2*X)
        else:
            c=r*(m+k*(2*x-m))
            v+=c*bounds(m,k-1)[int(c<0)]
    return v*U//(W*R0*(2*X))

def absmax(a):return max(abs(int(a.min())),abs(int(a.max())))

def price(s,t,a,b,probe,poly):
    assert all(0<=y<C and 0<=q<=C and 0<w<=2*W for y,q,w in probe)
    assert 1<=len(probe)<=100 and all(0<=k<=1593 for k,_ in poly)
    assert -A<=a<=10*A and 0<b<=15*A
    # Each of these entries is a Python int until array construction.
    L=np.array([[xb(x,m,y,w,b) for y,q,w in probe] for x,m in gx],dtype=I)
    R=np.array([[pa(p,m,q) for y,q,w in probe] for p,m in gp],dtype=I)
    assert L.min()>=0 and absmax(L)<2**40 and absmax(R)<2**30
    # Below: signed overflow impossible even for absolute dot sums.
    err=np.minimum(R,0).sum(1)
    limit=int(L.sum(1).max())*absmax(R)+absmax(err)
    assert limit<2**61
    D=np.array([strip_D(x,m,poly) for x,m in gx],dtype=I)
    T=np.array([ceildiv(x**t*FB,X**t) for x,m in gx],dtype=I)
    J=np.array([ceildiv(p**s*FA,P**s) for p,m in gp],dtype=I)
    assert 0<=min(J)<=max(J)<=FA and 0<=min(T)<=max(T)<=FB
    add=np.array([ceildiv(U*a*(4*p*p if a>=0 else m*(4*p-m)),4*A*P*P) for p,m in gp],dtype=I)
    assert limit+U+absmax(add)+absmax(D)+100*U<2**63
    xc=np.array([x*(P//X) for x,m in gx],dtype=I)
    pc=np.array([p for p,m in gp],dtype=I)
    ans=-2**63
    for j in range(0,len(gx),128):
        i=slice(j,j+128)
        low=L[i]@R.T+err
        Q=T[i,None]*J+add-D[i,None]-low
        H=pc-xc[i,None]
        u=Q.shape[0]//2
        l=np.full(u,-100*SL,dtype=I);r=-l
        def evals(beta):
            assert absmax(beta)<=100*SL
            return Q-H*np.repeat(beta,2)[:,None]
        for _ in range(26):
            mid=(l+r)//2
            k=evals(mid).reshape(u,-1).argmax(1)
            sign=H.reshape(u,-1)[np.arange(u),k]>0
            l=np.where(sign,mid,l);r=np.where(sign,r,mid)
        # Any slope per strip is legal. Check all corners explicitly.
        mx=np.minimum(evals(l).reshape(u,-1).max(1),evals(r).reshape(u,-1).max(1))
        ans=max(ans,int(mx.max()))
    return F(ans,U)

pure=[(2,0,411),(5,0,361),(10,383,324),(20,383,299),(10,393,320),
      (20,393,287),(40,393,270),(80,393,262),(10,403,310),(20,403,262),
      (40,403,232),(80,403,218)]
mixed=[(3,0,3801),(2,1,2571),(3,1,2488),(4,1,2423),(5,1,2375),(2,2,1874),(3,2,1839)]
def verify(raw,pures,mixes):
    l,u,r=moments(raw)
    for flag,targets,data in [(False,pure,pures),(True,mixed,mixes)]:
        assert len(targets)==len(data)
        for (s,t,cap),(ds,dt,h,i,j,probe,poly) in zip(targets,data):
            assert [ds,dt,h]==[s,t,740]
            assert i<=0 if flag else i>=0
            m0=F(393 if flag else t,1000)
            y=price(s,t if flag else 0,i,j,probe,poly)
            ed=F(sum(v*(u[k] if v>0 else l[k]) for k,v in poly),r*W)
            total=y+ed-F(i,A)*m0+F(j,A)*(F(127281,10**6)+penalty(probe)-F(74000,1280036))
            bound=F(cap,10000 if flag else 1000)
            print("mix" if flag else "pure",s,t,"upper in 1e-9 units:",-((-total*10**9)//1),flush=True)
            assert total<bound
    print("19 exact grid caps passed",flush=True)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit('Run with assertions enabled (not -O)')
    verify(table(),*(loads((HERE/name).read_text(encoding="utf-8"))
                      for name in ("kappa_caps.json","mixed_caps.json")))
