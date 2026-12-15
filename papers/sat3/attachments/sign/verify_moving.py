"""Sign XIII, Python 3.9+ with assertions; standard library only.
Scalar intervals from South XVI. Quadrature coefficients checked as in North V.
"""
from fractions import Fraction as F
from math import factorial,comb
raw=[
    [1,4291990799,4291995953],
    [2,2672612650,2672628638],
    [3,1918211014,1918231269],
    [4,1483542034,1483563738],
    [5,1201681240,1201703210],
    [6,1004597915,1004619648],
    [7,859379518,859400799],
    [8,748164749,748185482],
    [9,660425575,660445728],
    [10,589556762,589576345],
    [11,531206653,531225681],
    [12,482393103,482411621],
    [13,441005153,441023172],
    [14,405507392,405524968],
    [15,374756944,374774104],
    [16,347885910,347902665],
    [17,324223725,324240101],
    [18,303244371,303260390],
    [19,284529544,284545249],
    [20,267742594,267757998],
    [21,252609629,252624746],
    [22,238905634,238920480],
    [23,226444099,226458686],
    [24,215069162,215083507],
    [25,204649616,204663731],
    [26,195074250,195088147],
    [27,186248196,186261909],
    [28,178090090,178103623],
    [29,170529736,170543097],
    [30,163506280,163519479],
    [31,156966722,156979769],
    [32,150864698,150877598],
    [33,145159482,145172237],
    [34,139815152,139827778],
    [35,134799930,134812431],
    [36,130085589,130097968],
    ]

def expbound(x,N):
    a=F(1)
    for i in range(N,0,-1):
        a=a*x/i+1
    return a

def price():
    lower=F('12.80034')
    upper=F('12.80036')
    mass=[(0,192600),(16,6116189),(18,2574756),(38,431906),(40,12758817),
          (68,1819855),(70,2053457),(100,76553)]
    rows=[(F(z,100),F(w,10**8)) for z,w in mass]
    def val(k):
        a=F(k+1,2)
        coeff=F(1)
        S=F(0)
        D=F(1)
        for j in range(1,36):
            coeff*=1-(1+a)/j
            D+=coeff
            S+=coeff*F(raw[j-1][1 if coeff<0 else 2],10**10)**2
        S+=max(0,-D)*F(raw[35][2],10**10)**2
        assert S<0
        return expbound(lower*S,76)
    for k in range(15):
        assert sum(w*z**k for z,w in rows if k<14 or z==1) >= val(k),k
    K=F('.65')
    assert K**2/upper>F('.033')
    assert expbound(-F('.033'),8)<F('.96754')
    assert expbound(K,20)+2*K**21/factorial(21)<F('1.91555')
    J=[[0]*10 for i in range(10)]
    for z,w in rows:
        A=[[0]*10 for i in range(10)]
        for i in range(10):
            for j in range(10):
                A[i][j]=((i+j==0)+(1-z)*((A[i-1][j] if i else 0)+(A[i][j-1] if j else 0))
                         +z*(A[i-1][j-1] if i*j else 0))/(2-z)
                J[i][j]+=w*(F('.96754')*A[i][j]+F('.03246')*F(comb(i+j,i),2**(i+j+1)))
    v=[10**8,33355157,13164214,5724171,2658303,1297222,659329,347710,190419,108888]
    W=sum(w for z,w in rows)
    vals=[]
    for i,row in enumerate(J):
        vv=W*v[-1]+sum(x*(z-v[-1]) for x,z in zip(row,v))
        vals.append(upper*F(raw[i][2],10**10)*vv/v[i])
    print('Schur price upper, millionths',-(-max(vals)*10**6//1))
    assert max(vals)*F('1.91555')<F('1.94')

def shape():
    assert F(raw[0][2],10**10)-F('.368')<F('.23')*F(raw[1][1],10**10)
    assert 100*raw[3][1]>77*raw[2][2]
    B=10**21
    def dyad(a,b):
        assert b<=a<=2*b
        x=a-b
        y=a+b
        L=B*x//y
        ans=0
        for j in range(24):
            ans+=L//(2*j+1)
            L=L*x*x//(y*y)
        return 2*ans
    D=dyad(2,1)
    H=1000
    def ln(a,b):
        assert 0<a<b
        n=b.bit_length()-a.bit_length()
        if a<<n<b:
            n+=1
        l=dyad(a<<n,b)
        return n*D-l-H,n*(D+H)-l
    L,R=ln(1,3)
    assert 4*(5*(D+H)-3*L)*100<83*(3*(2*D-R)-4*31*B//10000)
    T=10**9
    def val(u):
        lo,hi=[0]*5,[0]*5
        for i in range(1,5):
            v=(T-u)**i
            d=T**i-v
            a,b=ln(d,T**i)
            lo[i]=a*d//v
            hi[i]=-(-b*d//v)
        return 3*lo[1]-3*hi[2]+lo[3],4*hi[1]-6*lo[2]+4*hi[3]-lo[4]
    i=3*T//1000; j=0
    left=val(i)[0]
    while i<23*T//100:
        nxt=min(23*T//100,i*1001//1000)
        l,h=val(nxt)
        assert 83*left>100*h,i
        i=nxt;left=l;j+=1
    print('shape intervals',j)

def certify(z,d=0):
    if min(z)>=0:
        return 1
    assert z[0]>=0 and z[-1]>=0 and d<40,(d,z)
    L=[z[0]]
    H=[z[-1]]
    while len(z)>1:
        z=[(a+b)/2 for a,b in zip(z,z[1:])]
        L.append(z[0])
        H.append(z[-1])
    return certify(L,d+1)+certify(H[::-1],d+1)

def tangent():
    a,b,r=F('.06714'),F('.570545'),F('.11878')
    t,h=F('.75'),F('.11644')
    q=F('.9036')
    assert t*q+h*F('1.94')<q
    A=4*a*q+4*b-4*r/q-2
    C=F(4,3)-4*a*q-2*b+F('.83')*a*q
    print('two prices',float(A),float(A+C))
    assert max(A,A+C)<-F('.0005')
    T=16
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
        print('tangent',side,certify([v/comb(T-2,j) for j,v in enumerate(co)]))

assert __debug__ and all(i==j+1 for j,(i,a,b) in enumerate(raw))
price()
shape()
tangent()