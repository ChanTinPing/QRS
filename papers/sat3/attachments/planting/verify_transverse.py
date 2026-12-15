"""Three-SAT, all transverse blocks at the AV-selected zero.
Python 3, python-flint 0.9.0. Run with assertions enabled.
The Fourier mesh error is Achlioptas--Vorobyev v2, (34).
"""
from flint import arb as R, acb, ctx, arb_mat as Mat
from math import comb, factorial, prod
from bisect import bisect_left

assert __debug__
D,N,CUTOFF,H = 8,32,16,1593
orders=list(range(1,37))
while orders[-1] < H:
    orders.append(min(H,(orders[-1]*111+99)//100))
J=len(orders)

def hull(l,u):
    return R(l).union(R(u))

def col(v):
    return Mat(len(v),1,v)

def interp():
    # Interpolate c_h^2 from six neighboring orders; h is one-based.
    basis=[]
    for h in range(1,H+1):
        j=bisect_left(orders,h)
        if h==orders[j]:
            basis.append(([(j,R(1))],None,R(0)))
            continue
        S=list(range(min(j-3,J-6),min(j-3,J-6)+6))
        fs=[]
        for k in S:
            fs.append((k,prod(R(h-orders[t])/(orders[k]-orders[t])
                                     for t in S if t!=k)))
        a=orders[S[0]]
        r=max(1,a//4)
        i=bisect_left(orders,r+1)-1
        w=abs(prod(h-orders[t] for t in S))
        # sup_{s>=0} s^6 exp(-(a-orders[i])s)
        E=R(w)/factorial(6)*(6/(R(1).exp()*(a-orders[i])))**6
        basis.append((fs,i,E))
    return basis

def build():
    ctx.prec=280
    pi=R.pi()
    base=interp()
    storeidx={h:i for i,h in enumerate(orders)}
    AA=[]; RR=[]; QQ=[]
    tail=R(0)
    for j in range(64*D+1):
        t=R(j)/D
        g=[2/(t*(pi*t).sinh()) if j else R(0),2/(pi*t).cosh()]
        for n in range(N+1):
            if n==2 and j==0:
                g[0]=1/pi
            elif n>=2:
                g[n%2]*=(t*t+R((n-2)**2)/4)/(n*(n-1))
            if j+n==0:
                continue
            b=g[n%2]/(2*D if j else 4*D)
            z=acb(R(n)/2,t)
            if j>CUTOFF*D:
                # A common bound for all orders, by the ratio of coefficients.
                d=z.real*z.real+t*t
                p=d
                k=1
                while not d < (n+2)*k+1:
                    p*=((k-z.real)**2+t*t)/(k+1)**2
                    k+=1
                tail+=b*p.sqrt()
                continue
            v=-z
            A=[R(0)]*J
            E=[R(0)]*J
            Q=[R(0)]*J
            for h,(fs,ix,w) in enumerate(base,1):
                x=v.real
                for k,c in fs:
                    A[k]+=x*c
                if ix is not None:
                    E[ix]+=abs(x)*w
                if h in storeidx:
                    Q[storeidx[h]]=x*b*h
                v*=(h-z)/(h+1)
            AA+=A
            RR+=E+[abs(v)]
            QQ+=Q
    print('Fourier columns',J,'rows',len(QQ)//J,'mesh tail',tail)
    ctx.prec=96
    # Reduce working precision after construction.
    M=len(QQ)//J
    A=Mat(M,J,[x+0 for x in AA])
    E=Mat(M,J+1,[x+0 for x in RR])
    Q=Mat(M,J,[x+0 for x in QQ]).transpose()
    intercept=col([R(1)/2-sum(R(1)/h for h in range(1,k))/(2*pi*D)
                   for k in orders])
    return A,E,Q,intercept,tail

def node_env():
    ctx.prec=96
    return hull(R("4.2667842939637"),R("4.2667842940246"))*3/2

def orbit(grid,stages=110):
    la=node_env()
    A,E,Q,base,tail=grid
    M=A.nrows()
    low=[R(1)/2**h for h in orders];high=low.copy()
    o=orders
    # sum c_h <= 4 is invariant by checking the updated inverse moment.
    err=tail+7/((R.pi()*D).exp()-1)
    def lift(v):
        return [v[bisect_left(o,h)] for h in range(1,H+1)]
    def once(low,high):
        c=lift(low)
        u=[high[bisect_left(o,h+1)-1] for h in range(1,H+1)]
        tl=(high[-1]*(4-sum(c))/2).upper()
        assert tl>=0
        zeta=(la*(sum(t*t for t in u[1:])+tl)).exp()
        assert zeta<5 and 1+zeta-(-la*u[0]**2).exp()<5
        # mode cap v_N by retaining the first four powers in (1-x)^4
        cap=(-2*la*(4*c[0]**2-6*u[1]**2+4*c[2]**2-u[3]**2)).exp()
        v=col([2*la*hull(l*l,r*r) for l,r in zip(low,high)])
        rad=E*col([2*la*t*t for t in high]+[2*la*tl])
        core=A*v
        ex=[];p=[];re=[]
        for i in range(M):
            x=core[i,0]+R(0,rad[i,0].abs_upper())
            l=max(R(-26),x.lower())
            r=min(R(0),x.upper())
            assert l<=r
            t=(l+r)/2
            g=t.exp()
            rem=max((l.exp()-g*(1+l-t)).upper(),(r.exp()-g*(1+r-t)).upper())
            ex.append(g)
            p.append(1-t)
            re.append(hull(0,rem)+R(0,(g*rad[i,0]).abs_upper()))
        # All Fourier nodes use the same uncertainty in v.
        B=Mat(J,M,[Q[h,i]*ex[i] for h in range(J) for i in range(M)])
        ans=base+B*col(p)+(B*A)*v+Q*col(re)
        lo=[];hi=[]
        for j,h in enumerate(o):
            m=ans[j,0]
            delta=err*h+cap*(R(h)/((2*(N+1))*2**N)).sqrt()
            lo.append(max(R(0),(m-delta).lower()))
            hi.append(min(R(1),(m+delta).upper()))
        assert all(x<=y for x,y in zip(lo,hi))
        return lo,hi
    for t in range(stages):
        low,high=once(low,high)
        if t%10==0:print('step',t+1,'m1',hull(low[0],high[0]),'m2',hull(low[1],high[1]))
    for j in range(30):
        testl=[(x-(u-x)/10-R("1e-9")).lower() for x,u in zip(low,high)]
        testu=[(u+(u-x)/10+R("1e-9")).upper() for x,u in zip(low,high)]
        assert min(testl)>0
        xx,vv=once(testl,testu)
        if all(x<a<=b<y for x,a,b,y in zip(testl,xx,vv,testu)):
            print("fixed interval passed",j)
            return testl,testu
        low=[min(x,x0) for x,x0 in zip(xx,low)]
        high=[max(x,x0) for x,x0 in zip(vv,high)]
    assert False

def schur(lo,hi):
    lam=node_env()
    M=10
    v=[R(t)/10000 for t in [10000,3556,1848,1178,850,664,546,465,406,360]]
    Z=[lam*hull(l*l,r*r) for l,r in zip(lo[:M+1],hi[:M+1])]
    A=[[R((-1)**k*comb(j,k)) for k in range(1,M+2)] for j in range(M+2)]
    Z0=[s.mid() for s in Z]
    def dot(X,Y):
        return sum(a*b for a,b in zip(X,Y))
    D0=[dot(t,Z0) for t in A]
    R0=[(dot(t,Z)-w).abs_upper() for t,w in zip(A,D0)]
    def poly(c):
        w=[x*d.exp() for x,d in zip(c,D0)]
        grad=[dot(f,w) for f in zip(*A)]
        return (sum(w)+dot(grad,[s-x for s,x in zip(Z,Z0)])+
                sum(a*hull(0,(r.exp()*r*r/2).upper()) for a,r in zip(w,R0)))
    def bern(a,val,shift=0):
        c=[R(0)]*(M+2)
        for t in range(a+1):
            for j in range(t,a+1):
                c[j+shift]+=val(t)*comb(a,t)*comb(a-t,j-t)*(-1)**(j-t)
        return poly(c)
    G=[bern(a,lambda j:v[min(j,M-1)],1).upper() for a in range(M+1)]
    assert all(x>y for x,y in zip(G,G[1:]))
    rates=[]
    for n in range(1,M+1):
        z=G[0]
        for a in range(1,M+1):
            tail=bern(a,lambda j:int(j<n)).lower()
            z+=(G[a]-G[a-1])*tail
        rates.append((2*lam*hi[n-1]*z/v[n-1]).upper())
    print('Schur bounds',rates)
    assert max(rates)<R(97)/100


if __name__=="__main__":
    l,u=orbit(build(),105)
    out=[(j,int((a*10**10).floor().unique_fmpz()),int((b*10**10).ceil().unique_fmpz())) for j,a,b in zip(orders,l,u)]
    print(out)
    schur(l,u)
