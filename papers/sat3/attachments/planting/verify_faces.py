"""South XXXVIII. A homogeneous lower box and three faces replace the
low radial certificate and all 23 posterior boxes of North IX.
Keep North IX and the two South inputs in the same directory.
Adapted from verify_integer_cone.py, North XV (7a273811).
"""
from verify_integer_matrix import (
    F, np, cd, isqrt, W, Z, E, X, S, N, T, table, tail, raw_matrix,
    tangent, rawbox, matrix_vector, enclose, score, fine
)
assert __debug__

def coarse(K,R,eta,b,mcap,hi):
    def fee(n,u):
        def H(m):
            return F(E*((2*E-3*b)*m+(E-3*b)*n),3*eta*(m+n)**2)
        assert 0<n<=u and 3*b>E and 2*b<E
        return min(H(n),H(u))
    te=[10000,5054,2884,1873,1319,983,763,612,503,423,361]+[350]*16
    assert len(te)==T+1 and all(x>=y>0 for x,y in zip(te,te[1:]))
    assert R.shape==(S+1,T+1,8,T+1)
    assert abs(R).sum((2,3)).max()<2**43
    vec=np.tile(np.array(te,np.int64),(8,1))
    h=R[-1].reshape(T+1,-1)@vec.ravel()
    for t in range(T+1):
        p=fee(hi[98+t],min(cd(E*mcap,1000),hi[t+1])) if t<T else fee(hi[28],hi[27])
        assert p-F(int(h[t]),te[t]<<42)>(F(18,100) if t<T else F(175,100))
    vec[:-1,:T]=0
    cut=R[:S,:T].reshape(N,-1)@vec.ravel()
    J=K.copy()
    for i,w in enumerate(W):
        z=F(int(cut[i]),te[i%T]<<42)+F(16,10000)
        assert 0<z<2
        J[i,i]+=cd(z.numerator*Z,z.denominator*w)
    assert np.max(abs(J).sum(1))<Z
    return J

def null(J,hi,u,eta,b):
    H=matrix_vector(np.maximum(J,0))
    d=2*E-3*b
    assert d>b>0
    for it in range(80):
        z=H(u)
        for i,w in enumerate(W):
            n=hi[2+i//T+i%T]
            c=(E-b)*n+cd(2*eta*w*int(z[i,0]),1<<24)
            a=cd(c+isqrt(c*c-b*d*n*n)+1,d)
            u[i,0]=min(int(u[i,0]),cd(a*a-n*n,1<<57))
        assert 0<=u.min() and u.max()<X//5
    def fee(i):
        n=hi[2+i//T+i%T]
        m=isqrt(n*n+(int(u[i,0])<<57))+1
        def p(x):
            return F(E*((2*E-3*b)*x+(E-3*b)*n),3*eta*(x+n)**2)
        return min(p(n),p(m))
    # Rounded down at 2^36; all later proposals for the positive witness are optional.
    prices=[int(fee(i)*(1<<36)) for i in range(N)]
    assert min(prices)>0
    x=np.ones((N,1),np.int64)*(1<<21)
    for it in range(30):
        z=H(x)
        a=[cd(int(y)*w,p) for y,w,p in zip(z[:,0],W,prices)]
        A=max(a)
        assert A>0
        x[:,0]=[(v<<21)//A+1 for v in a]
    assert x.min()>0 and x.max()<2**22
    z=H(x)
    top=max(cd((int(y)*w<<36)*10**12,int(r)*p*Z)
            for y,w,p,r in zip(z[:,0],W,prices,x[:,0]))
    print("homogeneous bound in units 1e-12:",top,flush=True)
    assert top<997*10**9


def run(K,R,lo,hi):
    eta,b=tangent(73)
    assert 83*E<100*eta<85*E and 375*E<1000*b<376*E
    J=np.maximum(coarse(K,R,eta,b,383,hi),0)
    l,u=rawbox(lo,hi,[372,383],False)
    v=u.copy();v[0]=l[0]
    null(J,hi,v,eta,b)
    def face(K,M,points,eta,b,limit):
        L=np.zeros((N,len(points)),np.int64)
        U=np.repeat(M,len(points),axis=1)
        for i,x in enumerate(points):L[0,i]=U[0,i]=x
        x0,x1,p,r=enclose(K,hi,L,U,eta,b,110)
        rates=score(K,hi,x0,x1,p,r,eta,b)
        assert len(rates)==len(limit) and all(y<x for x,y in zip(limit,rates))
    a=int(l[0,0]);z=int(u[0,0])
    assert (z-a)*10000<84*X
    assert 267*E<1000*hi[2]<268*E
    assert 370**2*E**2<(hi[2]**2+a*(E*E//X))*10**6
    assert (hi[2]**2+z*(E*E//X))*10**6<384**2*E**2
    assert 200*eta*int(J[0,0]) > 9*E*Z
    face(J,u,[z],eta,b,[0])
    eta,b=tangent(70)
    J=fine(K,R,eta,b,299,hi)
    l,u=rawbox(lo,hi,[383,393],True)
    a=int(l[0,0]);z=int(u[0,0])
    assert (z-a)*10000<79*X
    assert 380**2*E**2<(hi[2]**2+a*(E*E//X))*10**6
    assert int(J[0,0])>=0
    face(J,u,[a,z],eta,b,[-20000000,-1000000])

if __name__=="__main__":
    lo,hi=table()
    tail(hi)
    K,R=raw_matrix()
    run(K,R,lo,hi)
