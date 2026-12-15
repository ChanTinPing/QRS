"""North X. Exact posterior high range. Requires Python 3.10+, NumPy, assertions.
Read high_witnesses.txt (untrusted dyadic proposals). All arithmetic is integer
or rational in the default mode. Run with --all to replay North IX as well.
"""
from verify_integer_matrix import (
    S,T,N,W,Z,E,cd,tangent,fine,tail,raw_matrix,table,middle)
from math import isqrt
from fractions import Fraction as F
from pathlib import Path
import struct,zlib,base64,sys,numpy as np
assert __debug__

def read_witnesses():
    lines=Path(__file__).with_name("high_witnesses.txt").read_text("ascii").splitlines()
    witness={}
    for line in lines:
        h,s=line.split()
        fmt=struct.Struct('<608I20qI')
        r=zlib.decompress(base64.b85decode(s))
        q=fmt.unpack(r)
        witness[int(h)]=(q[:608],q[608],q[609:628],[q[628]])
    assert sorted(witness)==list(range(393,411))
    return witness

def parameters(h):
    assert 393<=h<=410
    return ((40,11,70) if h<395 else (50,10,75) if h<400 else
            (85,13,80) if h<403 else (115,16,80))
I=[0,T]
ia=[j for j in range(N) if j not in I]
nodes=[2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,22,25,28,31,35,39,43,48,54,61,69,77,85,91,95,97]
ntime=list(range(11))+[12,14,16,18,20,22,24,25]
def interpolate(Y,x,t):
    if t in x:return Y[x.index(t)]
    from math import prod
    j=sum(a<t for a in x)
    a=max(0,min(len(x)-6,j-3)); xx=x[a:a+6]
    return round(sum(F(Y[a+i]*prod(t-u for u in xx if u!=v),
                       prod(v-u for u in xx if u!=v)) for i,v in enumerate(xx)))
def reconstruct(te):
    r=[te[i:i+len(ntime)] for i in range(0,len(te),len(ntime))]
    assert len(r)==len(nodes)
    a=[[interpolate(x,ntime,t) for x in r] for t in range(T)]
    return [max(0,interpolate(row,nodes,s))*(E>>32) for s in range(2,98) for row in a]

def marked(h,Y,lo,hi,ks):
    # All coefficients in B linear part are integers/e. 
    from math import factorial
    lower=F(640017,100000);upper=F(640018,100000)
    def exp(x,m):return sum((-x)**i/factorial(i) for i in range(m+1))
    def psi(x):return sum((-x)**i/factorial(i+1) for i in range(6))
    l,u=F(h,1000),F(h+1,1000)
    muL,muH=F(lo[1],E),F(hi[1],E)
    L=(muL**2-u**2)*lower
    assert 0<L<1 and upper*F(hi[2],E)**2<F(458,1000)
    assert psi(F(458,1000))>F(802,1000)
    p=1-exp(L,4)
    H=1-2*muL
    assert 0<p<1 and 0<H<1 and min(ks)>0
    m=(l+u)/2
    pi=m-muH+(F(Y[0],E)+F(lo[2],E)**2-m*m-(u-l)**2/4)/(2*m)
    linear=[F(0)]*N
    linear[0]=1/(2*m)
    rows=[]
    for j in range(1,91):
        r=upper*min(muH**2-l**2,muH**2*F(j-1,j)**(j-1)/j)
        assert 0<=r<1
        p0=lower*(1-2*muH)*psi(r)
        p1=lower*exp(r,5)*F(802,1000)
        w=[int(E*p0)]+[int(p1*k) for k in ks[1:]]
        assert 0<min(w)<=max(w)<E
        shift=sum(a*(lo[j+t]**2-hi[j+t+1]**2) for t,a in enumerate(w))
        width=sum(a*(hi[j+t]**2-lo[j+t]**2+hi[j+t+1]**2-lo[j+t+1]**2) for t,a in enumerate(w))
        row=[((j-1)*T+t,-a) for t,a in enumerate(w)]
        if j>=2:
            row.extend(((j-2)*T+t,a) for t,a in enumerate(w))
            rows.append(row)
        z=F(shift+E*sum(a*Y[i] for i,a in row),E**3)
        q=F(1) if j==1 else p/2 if j==2 else F(0)
        pi+=q*z
        if j>=2:
            pi+=(z*z-F(width,E**3)**2)/H
            q+=2*z/H
        for i,a in row:linear[i]+=q*F(a,E)
    return pi,linear,rows,H
def ceiling(h,s,t,hi):
    levels=[(2,h+1),(5,361),(10,320),(20,287),(40,270),(80,262)]
    if h>=403:levels[2:]=[(10,310),(20,262),(40,232),(80,218)]
    z=levels[-1][1]
    for (a,u),(b,v) in zip(levels,levels[1:]):
        if a<=s<=b:z=F((s-a)*v+(b-s)*u,b-a);break
    return min(hi[t+1],cd(z.numerator*E,1000*z.denominator))
def base(h,J,lo,hi,ks,Y,rho):
    # Return exact upper f(Y), exact price d, and interval for gradient g.
    br,gamma,k=parameters(h)
    eta,b=tangent(k)
    beta=F(br,100000)
    pi,linear,rows,H=marked(h,Y,lo,hi,ks)
    f=-beta*gamma*pi
    YJ=products(J,[Y])[0]
    d=[];g=[];nL=[];nU=[]
    for i,w in enumerate(W):
        s,t=2+i//T,i%T
        n=hi[s+t];a=lo[s+t]
        nL.append(a*a);nU.append(n*n)
        m=isqrt(n*n+Y[i]*E)
        z=ceiling(h,s,t,hi)
        assert z>=a and m>=n>0
        u=isqrt(z*z+n*n-a*a)
        def price(v,up):
            num=(2*E-3*b)*(2*v+m)*m-3*b*n*n
            assert num>0
            return (num*E**2)//(6*eta*m*(v+up+m+1)**2)
        d.append(min(price(n,0),price(u,1)))
        f+=F(eta*YJ[i]*Y[i],E**3*Z)-F(((2*E-3*b)*m+(E-3*b)*n)*(m-n)**2,3*w*E**4)
        def slope(m):
            return F((m-n)*((2*E-3*b)*m-b*n),2*w*m*E**2)
        grad=(F(2*eta*YJ[i],E**2*Z)-slope(m))/beta-gamma*linear[i]
        if not i:grad-=F(rho,E)
        # g_i/E >= true gradient and record the downward uncertainty times Y_i
        gi=cd(grad.numerator*E,grad.denominator)
        g.append(gi)
        f+=F(Y[i],E)*(beta*(F(gi,E)-grad)+slope(m+1)-slope(m))
    assert min(d)>0
    return f,d,g,nL,nU,rows,beta*gamma*E/(eta*H)
def products(J,cols):
    assert max(abs(J).sum(1))<Z and len(cols)>0 and all(len(y)==N for y in cols)
    assert all(type(v)==int for x in cols for v in x)
    limbs=max((abs(v).bit_length()+20)//21 for x in cols for v in x)
    out=[[0]*N for x in cols]
    for l in reversed(range(limbs)):
        z=np.array([[(1 if v>=0 else -1)*((abs(v)>>(21*l))&((1<<21)-1))
                    for v in x] for x in cols],np.int64)
        r=np.einsum('ij,kj->ki',J,z).tolist()
        out=[[(a<<21)+b for a,b in zip(x,y)] for x,y in zip(out,r)]
    return out

DEL=cd(E,1000)
def certify_diagonal(J,d):
    C=abs(J)
    D=[(a-DEL)*Z-E*w*int(b) for a,w,b in zip(d,W,J.diagonal())]
    assert min(D)>0
    np.fill_diagonal(C,0)
    z=[0 if i in I else (1<<20) for i in range(N)]
    for r in range(26):
        p=products(C,[z])[0]
        if all(z[i]*D[i]>=W[i]*E*p[i] and z[i]>0 for i in ia):
            return r
        q=[(W[i]*E*p[i]<<29)//D[i] if i not in I else 0 for i in range(N)]
        m=max(q)
        z=[cd(a*((1<<21)-1),m) for a in q]
    raise AssertionError("diagonal certificate")
def hdot(rows,x):
    return [sum(a*x[i] for i,a in r) for r in rows]
def ht(rows,x):
    p=[0]*N
    for r,k in zip(rows,x):
        for i,a in r:p[i]+=a*k
    return p
def times(J,d,rows,tau,vectors):
    # input integer column vectors, output Av to nearest (or floor) integer.
    P=products(J,vectors)
    a,b=tau.numerator,tau.denominator
    outs=[]
    for v,p in zip(vectors,P):
        w=ht(rows,hdot(rows,v))
        outs.append([d[i]*v[i]//(E*W[i])-p[i]//Z+w[i]*a//(b*E*E)
                     for i in range(N)])
    return outs

def metric(d,J,rows,tau,L):
    # Integer proposal only: precondition with diagonal plus row Gram via a
    # tridiagonal solve. Approximation quality is immaterial to the proof.
    inv=[0 if i in I else L*Z*W[i]//(2*d[i]-W[i]*int(J[i,i])) for i in range(N)]
    assert min(inv)==0
    den=[];off=[0];ratio=[0]
    for j,r in enumerate(rows):
        c=(L*tau.denominator)//tau.numerator+sum(inv[i]*a*a for i,a in r)//(E*E)
        if j:
            z=dict(rows[j-1])
            x=sum(inv[i]*a*z.get(i,0) for i,a in r)//(E*E)
            off.append(x);ratio.append(x*L//den[-1])
            c-=x*ratio[-1]//L
        assert c>0
        den.append(c)
    def solve(x):
        b=[a//(L*E) for a in hdot(rows,[u*v for u,v in zip(inv,x)])]
        for j in range(1,len(rows)):b[j]-=ratio[j]*b[j-1]//L
        for j in reversed(range(len(rows))):
            b[j]=(L*b[j]-(off[j+1]*b[j+1] if j+1<len(rows) else 0))//den[j]
        return [u*(v-a//E)//L for u,v,a in zip(inv,x,ht(rows,b))]
    return solve
def dotv(a,b):return sum(x*y for x,y in zip(a,b))
def directions(J,d,rows,tau,steps=24):
    L=1<<56
    solve=metric(d,J,rows,tau,L)
    V=[[L if i==j else 0 for i in range(N)] for j in I]
    R=[[-a for a in r] for r in times(J,d,rows,tau,V)]
    P=[solve(r) for r in R]
    R0=[dotv(r,p) for r,p in zip(R,P)]
    for it in range(steps):
        if max(R0)<1<<46:break
        AP=times(J,d,rows,tau,P)
        for j in range(2):
            if R0[j]<1<<46:continue
            p=P[j];a=AP[j];s=R0[j];t=dotv(p,a)
            if t<=0:continue
            V[j]=[u+v*s//t for u,v in zip(V[j],p)]
            r=[u-v*s//t for u,v in zip(R[j],a)]; R[j]=r
            b=solve(r)
            q=dotv(r,b);R0[j]=q
            P[j]=[u+v*q//s for u,v in zip(b,p)]
    assert all(V[a][i]==L*int(a==b) for a in range(2) for b,i in enumerate(I))
    return V,L
def schur(J,d,rows,tau,V,L):
    # Exact AV as Fractions.
    B=[]
    for v,p in zip(V,products(J,V)):
        w=ht(rows,hdot(rows,v))
        B.append([F(d[i]*v[i],E*W[i])-F(p[i],Z)+tau*F(w[i],E**2)
                  for i in range(N)])
    def entry(x,y):
        return (dotv(V[x],B[y])-1000*sum(W[i]*B[x][i]*B[y][i] for i in ia))/L**2
    return entry(0,0),entry(0,1),entry(1,1)

POW=list(range(1,9))+[10,12,16,24,36,56,70,108,166,255,390]
def majorant(g,w,extra,lo,hi,m=320,n=1440):
    # z mesh denominator 2^26; horizontal positive prices scale 2^27.
    B=1<<26;U=1<<27;D=1<<36
    z=sorted(set([B-B*(n-i)**3//n**3 for i in range(n+1)]+extra))
    assert z[0]==0 and z[-1]==B
    zz=np.asarray(z,np.int64)
    x=np.empty((391,len(z)),np.int64);x[0,:]=D
    for j in range(390):x[j+1]=(x[j]*zz)>>26
    P=np.minimum(D,x+np.arange(391,dtype=np.int64)[:,None])
    # x/D <= z^j <= P/D
    assert sum(abs(a) for a in g)<100*E
    gc=np.array([cd(max(0,a),E//U) for a in g],np.int64).reshape(S,T)
    assert gc.sum()<101*U
    arg=(P[:T]+(D//U-1))>>9
    prices=(np.einsum("st,tz->zs",gc,arg)+U-1)>>27
    total=prices.sum(1).tolist()
    assert min(total)>=0 and max(total)<101*U
    vprice=np.array([cd(i*U,m+i) for i in range(m+1)],np.int64)
    hf=np.empty((S,m+1),np.int64)
    power=U
    factor=m*m-np.arange(m+1,dtype=np.int64)**2
    for i in range(S):
        power=(power*factor+m*m-1)//(m*m)
        hf[i]=power
    hsum=prices@np.arange(1,S+1,dtype=np.int64)
    coeff=[]
    other=[]
    for v,s in zip(z,total):
        t=isqrt((B-v)*(E**2//B))
        a=cd(1280036*U*E,100000*t) if t else None
        coeff.append(a if a and a<=256*U else 0)
        other.append(s+cd(1280036*U*E,100000*(E+t)))
    tab=np.einsum("zs,sv->zv",prices,hf)+np.array(coeff,np.int64)[:,None]*vprice
    grid=tab.max(1).tolist()
    Lx=[x[j-1].tolist() for j in POW]
    Hx=[P[j-1].tolist() for j in POW]
    curvature=[P[j-3].tolist() for j in POW[2:]]
    assert len(w)==len(POW) and all(isinstance(v,int) for v in w)
    first=[];second=[]
    for i,(b,a) in enumerate(zip(grid,coeff)):
        f=sum(k*(l[i] if k>=0 else u[i]) for k,l,u in zip(w,Lx,Hx))
        f//=E*D//U
        second.append(other[i]-f)
        first.append(cd(b,U)+cd(int(hsum[i])+a,4*m*m)-f if a else None)
    eps=0
    for i in range(1,len(z)):
        s=max(second[i-1],second[i])
        if first[i-1] is not None and first[i] is not None:
            s=min(s,max(first[i-1],first[i]))
        cur=sum(max(0,k)*(j-1)*(j-2)*q[i] for k,j,q in zip(w[2:],POW[2:],curvature))
        eps=max(eps,s+cd(cur*(z[i]-z[i-1])**2*U,8*E*D*B*B))
    value=F(eps*hi[1]**2,U*E*E)
    value+=F(sum(a*(lo[j] if a<0 else hi[j])**2 for a,j in zip(w,POW)),E**3)
    return value,eps
def certify(h,J,lo,hi,ks,wit):
    te,rho,weights,extra=wit[h]
    beta,gamma,k=parameters(h)
    beta=F(beta,100000);eta=F(tangent(k)[0],E)
    Y=reconstruct(te)
    assert len(Y)==N and min(Y)>=0
    f,d,g,nL,nU,rows,tau=base(h,J,lo,hi,ks,Y,rho)
    certify_diagonal(J,d)
    V,L=directions(J,d,rows,tau)
    a,b,c=schur(J,d,rows,tau,V,L)
    l,u=F(h,1000),F(h+1,1000)
    ml,mh=F(lo[1],E),F(hi[1],E)
    pl=l*l-F(nU[0],E**2)-F(Y[0],E)
    pu=u*u-F(nL[0],E**2)-F(Y[0],E)
    ql=(l*l/mh)**2-F(nU[T],E**2)-F(Y[T],E)
    qu=(u-(ml-u)**2/(1-ml))**2-F(nL[T],E**2)-F(Y[T],E)
    a0=max(abs(pl),abs(pu))
    a1=max(abs(ql),abs(qu))
    loss=eta*(max(0,-a)*a0*a0+2*abs(b)*a0*a1+max(0,-c)*a1*a1)
    v,_=majorant(g,weights,extra,lo,hi)
    score=v+(f+F(81,10**7)*eta+loss)/beta
    score-=F(sum(a*(y*E+(plow if a>=0 else phigh)) for a,y,plow,phigh in zip(g,Y,nL,nU)),E**3)
    score+=max(pl*rho,pu*rho)/E
    return cd(score.numerator*10**12,score.denominator)

def main(all_boxes):
    lo,hi=table()
    ks=tail(hi)
    K,R=raw_matrix()
    if all_boxes:
        results=middle(K,R,lo,hi,60,False,list(range(315,376,5)),75)
        results+=middle(K,R,lo,hi,80,False,[375,377,379,381,382,383],125)
        results+=middle(K,R,lo,hi,70,True,[383,385,387,389,391,392,393],90)
        assert len(results)==23 and max(results)<-10**6
        print("IX: all 23, worst in 1e-12 units",max(results),flush=True)
    wit=read_witnesses()
    prev=0
    results=[]
    for h in range(393,411):
        k=parameters(h)[2]
        if k!=prev:
            J=fine(K,R,*tangent(k),270,hi)
            prev=k
        price=certify(h,J,lo,hi,ks,wit)
        print("high",h,price,flush=True)
        assert price<740000000000
        results.append(price)
    print("X: all 18, worst in 1e-12 units",max(results))
if __name__=="__main__":
    assert sys.argv[1:] in ([],["--all"])
    main(len(sys.argv)>1)
