"""XVI, another arithmetic route: AV-selected scalar law and ten Schur rows.
Pure Python 3.10+. Run with assertions; no third-party code or numerical tables
except the downstream intervals being tested for inclusion.
"""
from ast import Assign,Name,literal_eval,parse
from bisect import bisect_left
from fractions import Fraction as Fr
from math import comb, factorial, isqrt, prod
from pathlib import Path
if not __debug__:
    raise SystemExit("assertions must be enabled")

def cd(a,b):return -((-a)//b)
def risqrt(a):return 0 if not a else 1+isqrt(a-1)
def table():
    path=Path(__file__).with_name("verify_null_arm.py")
    for v in parse(path.read_text(encoding="utf-8")).body:
        if isinstance(v,Assign) and isinstance(v.targets[0],Name) and v.targets[0].id=="raw":
            return literal_eval(v.value)
    raise AssertionError("missing interval table")

# All orbit quantities are in F units, auxiliary mesh in W units.
B=108; C=448
F=1<<B; W=1<<C
P=56; V=1<<P; K=128
assert K>2*P+14 and B>P
N=32;H=1593;D=8
orders=list(range(1,37))
while orders[-1]<H:orders.append(min(H,cd(orders[-1]*111,100)))
J=len(orders)
assert J==72

def pi():
    # Machin 16 atan(1/5)-4 atan(1/239); 120 even terms, one-term remainder.
    def at(q):
        p=q;s=t=0
        for i in range(120):
            den=(2*i+1)*p
            num=W if i%2==0 else -W
            s+=num//den;t+=cd(num,den)
            p*=q*q
        return s,t+cd(W,241*p)
    a,b=at(5);c,d=at(239)
    return 16*a-4*d,16*b-4*c
PL,PH=pi()
assert 3*W<PL<PH<4*W and PH-PL<5000

def exp0(u,scale=F,n=28):
    # Point argument x=u/scale in [0,1/4]. Floor Taylor terms.
    assert 0<=4*u<=scale
    a=s=scale
    for i in range(1,n+1):
        a=a*u//(scale*i);s+=a
    # Error on each term is <2 units; next and later terms cost <=2 units.
    return s
assert 4**29*factorial(29)>F and 4**73*factorial(73)>W
def exp(u):
    # x=u/F in [-32,32], evaluate at |x|/128, then square seven times.
    assert abs(u)<=32*F
    a=exp0(abs(u)>>7)
    b=a+64
    for i in range(7):
        a=a*a>>B;b=cd(b*b,F)
    if u>=0:return a,b
    return F*F//b,cd(F*F,a)
def gammas():
    # e^(pi/8), via argument pi/16 and one squaring.
    u=exp0(PL//16,W,72);v=exp0(cd(PH,16),W,72)+150
    u=u*u>>C;v=cd(v*v,W)
    p=q=W
    for j in range(64*D+1):
        if j:
            p=p*u>>C;q=cd(q*v,W)
            a0=4*D*W**2//(j*(q-W**2//q))
            b0=cd(4*D*W**2,j*(p-cd(W**2,p)))
        else:
            a0=b0=0
        a1=4*W**2//(q+cd(W**2,q));b1=cd(4*W**2,p+W**2//p)
        for n in range(N+1):
            if n==2 and not j:
                a0=W**2//PH;b0=cd(W**2,PL)
            elif n>=2:
                r=j*j+16*(n-2)**2; den=64*n*(n-1)
                if n%2:a1=a1*r//den;b1=cd(b1*r,den)
                else:a0=a0*r//den;b0=cd(b0*r,den)
            if n+j==0:continue
            w=2*D if j else 4*D
            a,b=(a1,b1) if n%2 else (a0,b0)
            assert 0<a<=b
            yield j,n,a//w,cd(b,w)

def interpolation():
    E0=Fr(27182818284590,10**13)
    assert E0<sum(Fr(1,factorial(i)) for i in range(20))
    for h in range(1,H+1):
        j=bisect_left(orders,h)
        if orders[j]==h:
            yield j,None,0,None
            continue
        i=min(j-3,J-6)
        assert i>=0
        o=orders[i:i+6];a=o[0]
        b=bisect_left(orders,a//4+1)-1
        mul=[]
        for k in o:
            w=prod(Fr(h-r,k-r) for r in o if r!=k)
            mul.append(w.numerator*W//w.denominator)
        z=abs(prod(h-r for r in o))*Fr(1,720)*(6/(E0*(a-orders[b])))**6
        assert max(map(abs,mul))<4096*W
        yield i,mul,cd(W*z.numerator,z.denominator),b
def build():
    # Integer coefficients for exponent A, error E, outer weights Q.
    basis=list(interpolation()); rows=[];qt=[];tail=0
    # Error of rounding the complex recurrence at scale W.
    error=2*(H+1)*comb(H+24,23)
    assert error*F*H*4096*8<W
    for j,n,g,G in gammas():
        if j>16*D:
            # Bound maximum modulus over h>=1 via the unimodal ratio.
            r=j*j+16*n*n
            p=cd(r*W,64);h=1
            while r>=64*((n+2)*h+1):
                p=cd(p*((8*h-4*n)**2+j*j),64*(h+1)**2);h+=1
            tail+=G*risqrt(p*W)
            continue
        X=-(n*W//2);Y=-(j*W//8)
        a=[0]*J;e=[0]*(J+1);q=[]
        for h,(i,mul,rem,b) in enumerate(basis,1):
            if mul is None:
                a[i]+=X<<C
                assert ((G-g)*abs(X)+G*error)*h*F<W*W
                q.append((X*g*h)>>(2*C-B))
            else:
                for k,s in enumerate(mul):a[i+k]+=s*X
                e[b]+=(abs(X)+error)*rem
            r=8*h-4*n
            X,Y=(X*r+Y*j)//(8*(h+1)),(Y*r-X*j)//(8*(h+1))
        e[-1]=(risqrt(X*X+Y*Y)+error)*W
        a=[v>>(2*C-B) for v in a]
        e=[cd(v,1<<(2*C-B)) for v in e]
        assert len(q)==J and max(map(abs,a))<F*(1<<55)
        # Each true coefficient of a and q differs by at most 2/F.
        # Pack a scaled approximation of this row for the radius products.
        shift=max(0,max(map(abs,a)).bit_length()-B)
        assert shift<=55
        packed=sum((x>>(B-P+shift))<<(K*i) for i,x in enumerate(a))
        bound=max(map(abs,q))<<shift
        assert bound<F
        rows.append((a,[abs(x) for x in a],e,packed,shift,bound))
        qt.append(q)
    assert len(rows)==4256
    intercept=[]
    t=0
    for h in range(1,H+1):
        if h in orders:
            intercept.append((F//2-cd((t+h)*F,2*D*PL),F//2-t*F//(2*D*PH)))
        t+=W//h
    # Mesh and periodization upper errors per unit h.
    mesh=cd(tail,1<<(2*C-B))
    alias=cd(7*F**2,exp((PL*D)>>(C-B))[0]-F)
    print("grid",len(rows),J,"tail / 1e-16",cd(mesh*10**16,F),flush=True)
    assert mesh*10**13<6483*F
    return rows,list(zip(*qt)),intercept,mesh+alias

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def limits():
    r=table()
    assert [i for i,l,h in r]==orders and all(0<l<h<10**10 for i,l,h in r)
    return [cd(l*F,10**10) for i,l,h in r],[h*F//10**10 for i,l,h in r]
LL=3*42667842939637; LH=3*42667842940246; R0=10**13 # 2 lambda
IL=[bisect_left(orders,i) for i in range(1,H+1)]
IU=[bisect_left(orders,i+1)-1 for i in range(1,H+1)]
def advance(grid,L,U):
    rows,cols,base,err=grid
    c=[L[i] for i in IL];u=[U[i] for i in IU]
    tail=cd(U[-1]*(4*F-sum(c)),2)
    assert tail>=0
    ex=exp(cd(LH*(sum(x*x for x in u[1:])+tail),2*R0*F))[1]
    inv=F+ex-exp(-cd(LH*u[0]**2,2*R0*F))[0]
    assert max(ex,inv)<5*F
    # Upper v_N by fourth degree, as in XVI.
    v0=4*c[0]**2-6*u[1]**2+4*c[2]**2-u[3]**2
    cap=exp(cd(max(-LL*v0,-LH*v0),R0*F))[1]
    lower=[(LL*y*y)//(R0*F) for y in L]
    upper=[cd(LH*y*y,R0*F) for y in U]
    mid=[(l+h)//2 for l,h in zip(lower,upper)]
    width=[h-m for m,h in zip(mid,upper)]
    bound=sum(upper)*2
    upper=upper+[cd(LH*tail,R0*F)]
    series=[]
    for a,b,e,packed,shift,_ in rows:
        cent=dot(a,mid);rad=dot(e,upper)+bound
        d=rad+dot(b,width)
        l=max(-26*F,(cent-d)//F);h=min(0,cd(cent+d,F))
        assert l<=h
        t=(l+h)//2
        g,gt=exp(t)
        def rem(x):
            y=F+x-t
            return exp(x)[1]*F-y*(g if y>=0 else gt)
        residual=max(0,rem(l),rem(h))
        # Lower, upper (before the shared deviations) in F^3.
        w=g*(cent+F*(F-t));r=g*rad+27*(gt-g)*F*F
        series.append((w-r,w+r+residual*F,g,packed,2*B-P-shift))
    dec=1<<(K-1);mask=2*dec-1
    lo=[];hi=[]
    for k,q,inter in zip(orders,cols,base):
        p=minus=plus=0
        for a,(l,h,g,row,r) in zip(q,series):
            if a<0:l,h=h,l
            minus+=a*l;plus+=a*h
            p+=((a*g)>>r)*row
        adj=0
        for w in width:
            x=((p+dec)&mask)-dec
            p=(p-x)>>K
            adj+=abs(x)*w
        assert not p
        adj=cd(adj+2*len(rows)*V*sum(width),V*V)
        extra=adj+2*len(rows)+err*k+cd(cap*risqrt(cd(k*F*F,2*(N+1)*(1<<N))),F)
        lo.append(max(0,inter[0]+(minus>>(3*B))-extra))
        hi.append(min(F,inter[1]+cd(plus,F**3)+extra))
    assert all(0<=l<=h<=F for l,h in zip(lo,hi))
    return lo,hi
def orbit(grid,rounds=105):
    l=[F>>i for i in orders]
    h=[cd(F,1<<i) for i in orders]
    z,LH=limits()
    for i in range(rounds):
        l,h=advance(grid,l,h)
        if i%10==0 or i+1==rounds:
            print("steps",i+1,"m1 in 1e-10",l[0]*10**10//F,cd(h[0]*10**10,F),
                  "in final box",sum(a<=b<=c<=d for a,b,c,d in zip(z,l,h,LH)),flush=True)
    a,b=advance(grid,z,LH)
    print("stored box closes",sum(i<=j<=k<=v for i,j,k,v in zip(z,a,b,LH)),"/ 72",flush=True)
    assert all(x<=min(i,j)<=max(k,m)<=y for x,i,j,k,m,y in zip(z,a,l,b,h,LH))
    return z,LH
def schur(lo,hi):
    n=10
    witness=[10000,3556,1848,1178,850,664,546,465,406,360]
    assert orders[:n+1]==list(range(1,n+2))
    Zlo=[Fr(LL*x*x,2*R0*F**2) for x in lo[:n+1]]
    Zhi=[Fr(LH*x*x,2*R0*F**2) for x in hi[:n+1]]
    Z=[(x+y)/2 for x,y in zip(Zlo,Zhi)]
    radius=[y-z for y,z in zip(Zhi,Z)]
    rows=[[(-1)**k*comb(j,k) for k in range(1,n+2)] for j in range(n+2)]
    def value(x,upper):
        y=x*F
        return Fr(exp(y.numerator//y.denominator+int(upper))[int(upper)],F)
    def calc(row):
        D=dot(row,Z)
        r=dot([abs(k) for k in row],radius)
        l=value(D,False)
        err=(value(D,True)-l)*(1+r)
        tail=value(D+r,True)*r*r/2
        return l,err,tail
    moments=[calc(row) for row in rows]
    def bern(a,val,shift=0):
        c=[0]*(n+2)
        for t in range(a+1):
            for j in range(t,a+1):
                c[j+shift]+=val(t)*comb(a,t)*comb(a-t,j-t)*(-1)**(j-t)
        w=[x*l for x,(l,_,_) in zip(c,moments)]
        uncertainty=sum(abs(dot(col,w))*v for col,v in zip(zip(*rows),radius))
        uncertainty+=sum(abs(x)*d for x,(_,d,_) in zip(c,moments))
        left=sum(min(x,0)*r for x,(_,_,r) in zip(c,moments))
        right=sum(max(x,0)*r for x,(_,_,r) in zip(c,moments))
        return sum(w)-uncertainty+left,sum(w)+uncertainty+right
    G=[bern(a,lambda j:witness[min(j,n-1)],1)[1] for a in range(n+1)]
    assert all(x>y>0 for x,y in zip(G,G[1:]))
    rates=[]
    for k in range(1,n+1):
        z=G[0]
        for a in range(1,n+1):
            tail=bern(a,lambda j:int(j<k))[0]
            z+=(G[a]-G[a-1])*tail
        rates.append(Fr(LH*hi[k-1],R0*F*witness[k-1])*z)
    assert max(rates)<Fr(97,100)
    print("Schur bounds / 1e-12",[cd(x.numerator*10**12,x.denominator) for x in rates])

if __name__=="__main__":
    low,high=orbit(build())
    print([(j,a*10**10//F,cd(b*10**10,F)) for j,a,b in zip(orders,low,high)])
    schur(low,high)
