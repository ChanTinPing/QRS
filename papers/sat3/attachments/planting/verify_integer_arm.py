"""North XI. Integer replay of the XXVII arm substitution bounds.
Uses only the 72 true boxes and two surrogate tables from verify_null_arm.py,
and the rational prior interpolation of verify_integer_caps.py.
"""
from ast import parse,literal_eval,Assign,Name
from fractions import Fraction as F
from math import isqrt,factorial
from pathlib import Path
from verify_integer_caps import moments
assert __debug__

def given(name):
    fn=Path(__file__).with_name("verify_null_arm.py")
    for s in parse(fn.read_text(encoding="utf-8")).body:
        if isinstance(s,Assign) and len(s.targets)==1 and isinstance(s.targets[0],Name) and s.targets[0].id==name:
            return literal_eval(s.value)
    raise AssertionError(name)

raw=given("raw");p=given("pxraw");q=given("armraw")
def cd(a,b):return -((-a)//b)
def up(x):return cd(x.numerator,x.denominator)
def up_root(x,den=10**15):
    assert x>0
    return F(isqrt((x.numerator*den**2)//x.denominator)+1,den)

BITS=160; B=1<<BITS
C=10**14; Q=10**22
assert len(p)==29 and len(q)==62
def check(a,n):
    assert all(0<x<=n and 0<w<=n for x,w in a) and sum(w for _,w in a)==n
check(p,C);check(q,Q)
assert max(x for x,w in p)<C

def primitive():
    L,U,R=moments(raw)
    H=len(U)-1
    tb=4*R-sum(L[1:])
    v=sum(x*x for x in U[1:])+U[-1]*tb
    assert 0<tb and v*100<41*R*R
    a=[B]*len(p);result=0
    for h in range(1,H+1):
        a=[y*x//C for y,(x,w) in zip(a,p)]
        f=sum(y*w for y,(x,w) in zip(a,p))//C
        g=f+h+1
        d=max(abs(U[h]**2*B**2-f**2*R**2),abs(L[h]**2*B**2-g**2*R**2))
        result+=d*d
    tail=F(tb*U[-1]**3,R**4)
    tail+=F(g**3,B**3)*sum(F(w*(y+H)*x,C*B*(C-x)) for y,(x,w) in zip(a,p))
    ans=up_root(F(result,(R*B)**4)+tail)
    print("primitive l2 upper, units 1e-15",up(ans*10**15),flush=True)
    assert ans<F(99,10**8)
    return ans

def approxlog(x,y):
    # 1 <= x/y <= 2.
    assert y<=x<=2*y
    u=(x-y)*B//(x+y)
    v=u*u>>BITS
    z=u;t=u
    for j in range(1,61):
        t=t*v>>BITS
        z+=t//(2*j+1)
    return 2*z
LOG2=approxlog(2,1)
def logratio(x,y):
    k=0
    while x<y:x*=2;k+=1
    assert k<=36
    return approxlog(x,y)-k*LOG2

def phase(x,y):
    # Real and imaginary parts of exp((x+iy)/B), times B.
    assert x*x+y*y<=(16*B)**2
    r,s=B,0
    for j in reversed(range(1,43)):
        den=32*j*B
        r,s=B+(x*r-y*s)//den,(x*s+y*r)//den
    for _ in range(5):
        r,s=(r*r-s*s)>>BITS,(2*r*s)>>BITS
    return r,s

K=52;D=14;H=25
lb=F(3*42667842939637,2*10**13)
ub=F(3*42667842940246,2*10**13)
lam=(lb+ub)/2

def law(a,n):
    check(a,n)
    re=[[0]*(K+1) for _ in range(D*H+1)]
    im=[[0]*(K+1) for _ in range(D*H+1)]
    for x,w in a:
        assert x*(1<<36)>=n
        root=isqrt(B*B*x//n)
        v=[w*B*B//(n*root)]
        for j in range(K):v.append(v[-1]*root>>BITS)
        c,s=phase(0,logratio(x,n)//D)
        r,t=B,0
        for u,y in zip(re,im):
            for j,b in enumerate(v):
                u[j]+=b*r
                y[j]+=b*t
            r,t=(r*c-t*s)>>BITS,(r*s+t*c)>>BITS
    return [[(x>>BITS,y>>BITS) for x,y in zip(r,i)] for r,i in zip(re,im)]

def poly(x,n):return sum(x**j/factorial(j) for j in range(n+1))
def pi_lower():
    def arctan(q,n):
        return sum(F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(n+1))
    return F(int(B*(16*arctan(5,39)-4*arctan(239,16))),B)
def arm():
    pair=[(C*C-x*y,v*w*(2 if j<i else 1)) for i,(x,v) in enumerate(p) for j,(y,w) in enumerate(p[:i+1])]
    inv=F(sum(cd(B*w,x) for x,w in pair),B)
    assert inv<F(141,100) and ub*(inv-1)<F(248,100)
    assert poly(F(-248,100),49)>F(1,12) and sum(F(w,x) for x,w in q)<12
    assert 8*(ub-lb)/2<F(4,10**10)
    f=law(pair,C*C);g=law(q,Q)
    pi=pi_lower()
    assert 3<pi<4
    step=up(B*poly(-pi/D,40))
    tau=B
    cost=0;eps=cd(B,10**12)
    for m,(r,t) in enumerate(zip(f,g)):
        if m==0:
            weights=[B,up(B/pi)]
        else:
            assert 0<tau<B
            weights=[cd(2*tau*B*B,B*B+tau*tau), cd(2*m*tau*B*B,D*(B*B-tau*tau))]
        for j,((x,y),(a,b)) in enumerate(zip(r,t)):
            if j>=2:
                weights[j%2]=cd(weights[j%2]*((D*(j-1))**2+4*m*m),4*D*D*j*(j-1))
            z,w=phase((x-B)*lam.numerator//lam.denominator,y*lam.numerator//lam.denominator)
            cost+=weights[j%2]*((abs(z-a)+eps)**2+(abs(w-b)+eps)**2)*(2 if m else 1)
        tau=cd(tau*step,B)
    alias=96/(poly(pi*D,160)-2)
    modes=F(48,2**(K+1))
    freq=96*(1+2/pi)/poly(pi*H/2,160)
    S=F(cost,2*D*B**3)
    result=up_root(S+alias+modes+freq)+F(4,10**10)
    print("upper grid and tails in 1e-20 units",*[up(x*10**20) for x in [S,alias,modes,freq]],flush=True)
    print("arm l2 upper, units 1e-15",up(result*10**15),flush=True)
    assert result<F(83,10**9)
    return result

if __name__=="__main__":
    v=primitive()
    w=arm()
    bound=up_root(4*F(141,100)*(F(640018,100000)*v+w)**2)
    print("thinning error upper, units 1e-15",up(bound*10**15))
    assert bound<F(152,10**7)
