"""North IX. Integer-only kernel for random 3-SAT; see INTEGER-MATRIX.md.
Independent of floating recurrence accuracy. By default only signed integer arrays.
SAT3_FAST=1 optionally applies BLAS just to exactly represented integers.
"""
from ast import parse,literal_eval,Assign,Name
from pathlib import Path
def given(name):
    fn=Path(__file__).with_name("verify_null_arm.py")
    for s in parse(fn.read_text(encoding="utf-8")).body:
        if isinstance(s,Assign) and len(s.targets)==1 and isinstance(s.targets[0],Name) and s.targets[0].id==name:
            return literal_eval(s.value)
    raise AssertionError(name)
armraw=given("armraw"); raw=given("raw")
from math import isqrt
from fractions import Fraction as F
import os,numpy as np
assert __debug__
FAST=os.getenv("SAT3_FAST","0")=="1"
def dot(A,B,k,l):
    # Exact integer multiply. In fast mode only exact binary integers
    # with EVERY absolute partial sum <2^53 enter the BLAS.
    assert A.dtype==B.dtype==np.int64
    assert A.shape[1]==B.shape[0] and A.shape[1]<<(k+l) <=2**53
    assert A.max()<1<<k and A.min()>=-(1<<k)
    assert B.max()<1<<l and B.min()>=-(1<<l)
    if FAST:return (A.astype(float)@B.astype(float)).astype(np.int64)
    return np.einsum("ij,jk->ik",A,B)
def limb(P,i,k):
    a=np.abs(P)>>(k*i)
    if i==0:a=a&((1<<k)-1)
    return np.where(P>=0,a,-a)
def momentdot(P,Q):
    # P at scale 2^37, Q at scale 2^47. Product at scale 2^42.
    P=np.array(P,np.int64);Q=np.array(Q,np.int64)
    assert P.min()>-2**38 and P.max()<2**38
    assert Q.min()>-2**42 and Q.max()<2**42
    y=0
    for i in range(2):
        a=limb(P,i,19).T
        for j in range(2):
            y+=(dot(a,limb(Q,j,21),19,21)>>(42-19*i-21*j))
    return y
def cd(a,b):return -((-a)//b)
T=26; S=96; N=S*T
R0=[2,4,8,15,26,40,62,98]
W=[s*(s-1) for s in range(2,98) for t in range(T)]
Z=1<<41 # weighted matrix
A0=10**22
X=1<<23 # box interval scale
E=1<<40 # scalar scale
D=1<<108 # coefficient scale
def series(p,q,v,n,inner):
    # recurrence before applying inverse (1-vz)^(-1)
    y=[D]+[0]*(n-1)
    if inner:y[1]=-v
    else:
        for j in range(1,n):y[j]=y[j-1]*v>>108
        yield y
    for i in range(1,n):
        z=[p*y[0]>>108];b=z[0]
        for j in range(1,n):
            b=(p*y[j]+q*y[j-1]+v*b)>>108
            z.append(b)
        y=z
        if not inner or i>=2:yield y
def armdata():
    assert len(armraw)==62 and sum(q for h,q in armraw)==A0
    assert all(0<h<=A0 and 0<q<=A0 for h,q in armraw)
    for a,l in armraw:
        for b,r in armraw:
            w=A0*(a+b)-a*b
            u=(A0-a)*b*D//w
            v=(A0-b)*a*D//w
            c=a*b*D//w
            assert (D-v-1)*10**11 > 7*D
            yield u,v,c,l*r
def block(data,plus):
    P=[];Q=[];G=[];H=[];Gf=[]
    for u,v,c,pq in data:
        w=D-v
        p,q=(u,c) if plus else (v,-v)
        L=[];g=[];gf=[]
        for y in series(p,q,v,99,True):
            L.extend(a>>71 for a in y[2:98])
            if plus:
                sums=[sum(y[j:k]) for j,k in zip(R0,R0[1:])]
                sums.append(w-sum(y[:98]))
                g.extend((a<<37)//w for a in sums)
                sums[0]+=sum(y[:2]);gf.extend((a<<37)//w for a in sums)
        P.append(L[:S*S])
        if plus:G.append(g);Gf.append(gf)
        R=[];h=[]
        for y in series(p,q,v,27,False):
            r=[(a*pq<<47)//(D*A0*A0) for a in y[:T]]
            R.extend(r)
            if plus:
                den=D*D*A0*A0
                h.extend((a*w*pq<<47)//den for a in y[:T])
                h.append(((D*D-w*sum(y[:T]))*pq<<47)//den)
        Q.append(R[:T*T])
        if plus:H.append(h)
    k=momentdot(P,Q)
    if not plus:return k
    r=momentdot(G,H).reshape((97,8,27,27)).transpose(0,2,1,3).copy()
    rf=momentdot(Gf,H).reshape((97,8,27,27)).transpose(0,2,1,3)
    r[-1]=rf[-1];r[:,-1]=rf[:,-1]
    return k,r
def raw_matrix():
    KK=RR=0;data=list(armdata())
    for i in range(0,len(data),512):
        g=data[i:i+512]
        k,u=block(g,True)
        KK+=k+block(g,False)
        RR+=u
        print('matrix',i+len(g),flush=True)
    k=KK.reshape((S,S,T,T)).transpose(0,2,1,3).reshape((N,N))
    k=k//(4*np.array(W,np.int64)[:,None])
    k=k+k.T
    assert np.max(abs(k))<2**41 and np.max(abs(RR))<2**43
    assert np.max(np.sum(abs(k),1))<Z
    return k,RR

def tail(hi):
    # Scalars; V rounded up to scale L and C,V down for K0.
    L=1<<64
    vs=[0]*3202;es=[0]*3202;cs=[0]*T
    tor=[0,0]
    for u,v,c,p in armdata():
        h0=(c>>(108-64));d0=v>>(108-64)
        for j in range(T):
            cs[j]+=p*h0
            h0=h0*d0>>64
        d=d0+1
        u=L
        for j in range(len(vs)):
            vs[j]+=p*u
            es[j]+=p*u*(L-d0)
            u=cd(u*d,L)
        a=cd(2*L*d,L+d)
        for i,g in enumerate([S+2,T+2]):tor[i]+=p*cd(a**g,L**(g-1))
    assert tor[0]*10**6 < 8633*L*A0*A0 and tor[1]*10**6 < 39044*L*A0*A0
    vs=[cd(x,A0*A0) for x in vs]
    es=[cd(x,L*A0*A0) for x in es]
    ks=[(x*E)//(L*A0*A0)-cd(E*28,10**6) for x in cs]
    hi2=[cd(j*j*L,E**2) for j in hi]
    norm=0
    for h in range(98,1594):
        for j in range(h,h+T):
            b=min(vs[j],cd(41*(h-1)*es[j],100))
            norm+=cd(b*b,h*(h-1))
    charge=F(norm,L*L)*F(1000,95)+F(T*41**2*es[1594]*vs[1594],L**2*950)
    assert (norm*10000+T*41**2*es[1594]*vs[1594])*10**8 < 198*950*L*L
    norm=0
    for t in range(26,1593):
        w=hi2[t+1]
        for s in range(2,1594):
            j=s+t
            norm+=cd(w*min(cd(41*es[j],100),cd(1000*vs[j],2718*(t+1))),s)
    val=F(2*norm,L*L)+F(82*vs[1594],100*L)*(F(41,159400)+F(2*hi[1593],E))
    assert val<F(355,10**8)
    print("integer tails in 1e-12 units",cd(charge.numerator*10**12,charge.denominator),cd(val.numerator*10**12,val.denominator),flush=True)
    return ks

def tangent(k):
    from math import factorial
    x=F(-k,100)
    assert -1<x<0
    L=sum(x**i/factorial(i) for i in range(40))
    U=L+x**40/factorial(40)
    def div(lo,hi):return hi/x,lo/x
    f,g0=div(L-1,U-1); g,G=div(f-1,g0-1)
    p,P=div(L-g0,U-f); q,Q=div(p-G,P-g)
    assert min(f,g,p,q)>0
    b=1+int(E*Q/p); eta=1+int(E*F(640018,100000)*(G-f*q/P))
    assert F(36,100)<F(b,E)<F(40,100) and F(74,100)<F(eta,E)<F(89,100)
    return eta,b
def fine(K,R,eta,b,mcap,hi):
    # nonincreasing integer branch table, units 1/2^18
    def fee(n,u):
        def H(m):return F(E*((2*E-3*b)*m+(E-3*b)*n),3*eta*(m+n)**2)
        assert n<=u
        return min(H(n),H(u))
    fs=[fee(hi[98+j],min(cd(E*mcap,1000),hi[j+1])) for j in range(T)]
    ft=[fee(hi[h+26],hi[27]) for h in R0]
    te=[10000,5054,2884,1873,1319,983,763,612,503,423,361]+[350]*15
    G=1<<18
    vs=np.zeros((8,T+1),np.int64)
    for i,c in enumerate([10000,11600,10794,8748,7347,6473,5579]):
        for j,w in enumerate(te):
            vs[i,j]=cd(c*w*G,10**8)
    assert np.max(abs(R).sum((2,3)))<2**43
    assert R.shape==(S+1,T+1,8,T+1)
    g1=R[-1,:T].reshape(T,-1)
    g2=R[np.array(R0)-2,T].reshape(8,-1)
    for h in range(200):
        assert abs(vs).max()<2*G
        a1=g1@vs.ravel();a2=g2@vs.ravel()
        for i,y in enumerate(fs):
            x=y-F(125,1000)
            vs[7,i]=cd(int(a1[i])*x.denominator,x.numerator<<42)
        for i,y in enumerate(ft):
            x=y-F(12,100)
            vs[i,T]=cd(int(a2[i])*x.denominator,x.numerator<<42)
        vs=np.maximum.accumulate(np.maximum.accumulate(vs[::-1,::-1],axis=0),axis=1)[::-1,::-1]
    assert 2*G>int(vs.max()) and 500*int(vs.min())>G
    assert np.all(vs[:-1]>=vs[1:]) and np.all(vs[:,:-1]>=vs[:,1:])
    r1=g1@vs.ravel();r2=g2@vs.ravel()
    assert all(y-F(int(a),int(c)<<42)>F(12,100) for y,a,c in zip(fs,r1,vs[-1,:T]))
    assert all(y-F(int(a),int(c)<<42)>F(11,100) for y,a,c in zip(ft,r2,vs[:,T]))
    w=vs.copy();w[:7,:T]=0
    cut=R[:S,:T].reshape(S*T,-1)@w.ravel()
    J=K.copy()
    for i in range(N):
        s=2+i//T; t=i%T
        g=int(vs[max(j for j,n in enumerate(R0) if n<=s),t])
        z=F(int(cut[i]),g<<42)+F(42,10**5)
        assert 0<z<2
        J[i,i]+=cd(z.numerator*Z,z.denominator*W[i])
    assert np.max(abs(J))<Z and np.max(abs(J).sum(1))<Z
    return J

def table():
    from verify_integer_caps import moments
    l,u,q=moments(raw)
    return [a*E//q for a in l],[cd(a*E,q) for a in u]
def matrix_vector(A):
    assert A.shape==(N,N) and A.max()<Z and A.min()>-Z
    assert int(np.sum(abs(A),axis=1).max())<Z
    if FAST:
        a=(A>>16).astype(float)
        b=(A&65535).astype(float)
    def mul(x):
        assert x.dtype==np.int64 and x.min()>=0 and x.max()<(1<<22)
        if not FAST:return np.einsum("ij,jk->ik",A,x)
        y=x.astype(float)
        return ((a@y).astype(np.int64)<<16)+(b@y).astype(np.int64)
    return mul
def rawbox(lo,hi,grid,mixed):
    targets=[(3,0,3801),(2,1,2571),(3,1,2488),(4,1,2423),(5,1,2375),(2,2,1874),(3,2,1839)]
    out=[]
    for i in range(N):
        s,t=i//T+2,i%T
        a=hi[t+1]
        if mixed:
            for j,v in [(5,361),(10,324),(20,299)]:
                if s>=j:a=min(a,cd(E*v,1000))
            for j,k,v in targets:
                if s>=j and t==k:a=min(a,cd(E*v,10000))
        u=[]
        for h in grid[1:]:
            z=cd(E*h,1000)
            if not mixed and s>2:z-=(lo[1]-z)**2//(E-lo[1])
            u.append(cd(min(a,z)**2-lo[s+t]**2,E**2//X))
        out.append(u)
    u=np.array(out,np.int64)
    l=np.zeros_like(u)
    l[0]=[(int(h*E//1000)**2-hi[2]**2)//(E**2//X) for h in grid[:-1]]
    assert 0<u.min() and 5*int(u.max())<X and np.all(0<=l) and np.all(l<=u)
    return l,u
def enclose(J,hi,la,ua,eta,b,rounds):
    # Invert the scalar stationarity equation with exact integer square roots.
    d=2*E-3*b
    assert d>b>0
    x0=la.copy();x1=ua.copy()
    size=x0.shape[1]
    a=matrix_vector(J);k=matrix_vector(abs(J))
    for step in range(rounds):
        p=a(x0+x1);q=k(x1-x0)
        l=(p-q)//2; u=(p+q)//2
        for i in range(1,N):
            n=hi[2+i//T+i%T]; c=(E-b)*n
            e=b*d*n*n; f=2*eta*W[i]
            y=x0[i];z=x1[i];cap=ua[i]
            for j in range(size):
                v=int(l[i,j])
                if v>0:
                    m=c+(f*v>>24)
                    w=(m+isqrt(m*m-e))//d
                    y[j]=max(y[j],min(cap[j],(w*w-n*n)>>57))
                v=int(u[i,j])
                if v<=0:z[j]=0
                else:
                    m=c+cd(f*v,1<<24)
                    w=cd(m+isqrt(m*m-e)+1,d)
                    z[j]=min(z[j],cd(w*w-n*n,1<<57))
        assert x0.min()>=0 and np.all(x0<=x1)
    return x0,x1,a(x0+x1),k(x1-x0)
def score(J,hi,x0,x1,p0,r0,eta,b):
    scale=E**4; P=2*X
    rates=[]
    for j in range(x0.shape[1]):
        total=0
        for i,w in enumerate(W):
            p=int(x0[i,j]+x1[i,j]);r=int(x1[i,j]-x0[i,j])
            a=int(p0[i,j]);d=int(r0[i,j])
            n=hi[2+i//T+i%T]
            m=isqrt(n*n+p*(E**2//P))
            L=((2*E-3*b)*m+(E-3*b)*n)*(m-n)**2//(3*w)
            def grad(c):
                return (c-n)*((2*E-3*b)*c-b*n)*(E**2//2)//(c*w)
            G=2*eta*a*(scale//(E*Z*P))
            h=max(abs(G-grad(m)),abs(G-grad(m+1)-1))
            total+=eta*(a*p+d*r)*(scale//(E*Z*P**2))-L+cd(h*r,P)
        z=F(total,scale)+F(81*eta,10**7*E)
        rates.append(cd(z.numerator*10**12,z.denominator))
    print("upper, units 1e-12:",rates,flush=True)
    return rates
def middle(K,R,lo,hi,k,prices,grid,steps):
    eta,b=tangent(k)
    J=fine(K,R,eta,b,299 if prices else 383,hi)
    L,U=rawbox(lo,hi,grid,prices)
    x0,x1,p0,r0=enclose(J,hi,L,U,eta,b,steps)
    return score(J,hi,x0,x1,p0,r0,eta,b)

def main():
    lo,hi=table()
    ks=tail(hi); assert min(ks)>0
    K,R=raw_matrix()
    r=middle(K,R,lo,hi,60,False,list(range(315,376,5)),75)
    r+=middle(K,R,lo,hi,80,False,[375,377,379,381,382,383],125)
    r+=middle(K,R,lo,hi,70,True,[383,385,387,389,391,392,393],90)
    assert len(r)==23 and max(r)<-10**6
    print("certified",len(r),"worst in 1e-12 units",max(r))

if __name__=="__main__": main()
