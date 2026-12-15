"""Exact parts of North V; takes the North IV checker as a sibling module."""
from fractions import Fraction as F
from math import comb, factorial
from verify_rows import RAW, control, prove, plus, mul, scale, powers, lin

a,b,r=F(644,10**4),F(5795,10**4),F(12454,10**5)
t,h=F(3,4),F(1204,10**4)
q=F(9036,10**4)
T=12

def trig():
    k=F(73,100)
    assert t+h*(sum(k**i/factorial(i) for i in range(21))+2*k**21/factorial(21)) < 1
    for y in (1,2):
        assert a*q*y*y+2*b*y-4*r/q-2+F(4,3)*(2-y) < -F(5,10000)

    def row(n,side):
        return (h*(a*n*(n-1)+side*(1-b)*n+1)+t*(side*b*n-1)+2*r+
           (2**n*(h*(b*F(n,2)-1)-r)+(2*t*a if n==2 else 0)
           if side==1 else 2**n*(t*(a*F(n*(n-1),4)-(1-b)*F(n,2)+1)-r)))
    for side in (1,-1):
        # For n>T all terms are positive after grouping.
        n=T+1
        if side==1:
            assert b*n>1 and h*(b*F(n,2)-1)>r
        else:
            assert a*n>(1-b)
            assert t*(a*F(n*(n-1),4)-(1-b)*F(n,2)+1)-r>t*(b*n+1)/2**n
        co=[row(i,side)*factorial(T)/factorial(i) for i in range(2,T+1)]
        y=powers({(0,1):1},T)
        z=powers({(0,0):1,(0,1):-1},T)
        P=lin([mul(y[i-2],z[T-i]) for i in range(2,T+1)],co)
        assert all((v*10**10).denominator==1 for v in P.values())
        print('tangent',side,*prove(control({ij:int(v*10**10) for ij,v in P.items()})))

def prior():
    # u=sqrt(1-z), w=sqrt(1-E[Z^2|z]/z)/u.
    C=[69553,-243923,3088524,-14204320,33335572,-37653423,16608820]
    d=3400000
    Z=powers({(0,0):1,(2,0):-1},len(C))
    P=plus(mul(plus(lin(Z[:-1],C),{(2,2):d}),{(0,0):1,(1,1):1}),{(0,1):-10**6})
    print('pair',*prove(control(P)))
    val=F(0)
    for j,c in enumerate(C):
        i,L,H=RAW[j]
        assert i==j+1
        val+=c*F(H if c>0 else L,10**10)**2
    val+=d*(F(RAW[0][2],10**10)**2-F(4245,10000)**2)
    result=2*F(640018,10**5)*val/10**6
    assert result<F(44,100)
    def expU(x):
        return sum(x**i/factorial(i) for i in range(21))+2*x**21/factorial(21)
    MU=F(4292,10**4)
    C2=F(267263,10**6)
    M0=1-2*F(42919,10**5)
    L=F(640018,10**5)
    # Scalar maximum from 1-E sqrt(a)>.1032
    assert F(267,1000)*sum((2*F(64,10)*F(1032,10**4))**i/factorial(i)
                          for i in range(13))>1
    bound=2*L*(C2*F(267,1000)+(MU-C2)*M0)
    assert (t+h*bound*expU(F(44,100))/q)<1
    print('kappa (millionths, upper)',-(-result*10**6//1))

if __name__=='__main__':
    assert __debug__
    trig()
    prior()
