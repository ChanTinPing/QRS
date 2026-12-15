"""Pulses, price, two probes: integer replay for the geometric trial. Python 3.10+."""
from math import comb, factorial, isqrt
from fractions import Fraction as R

if not __debug__:
    raise SystemExit('assertions required')

P = 10**18
F = 10**72
D = 3 * (42667842939638+42667842940245) * (F//(4*10**13))
M = 860
LOW = 42667842939638 * 3 * (F//(2*10**13))
HIGH = 42667842940245 * 3 * (F//(2*10**13))
r = 31*F//32


def mul(x,y):return x*y//F


def pw(x,n):
    y=F
    while n:
        if n&1:y=mul(x,y)
        x=mul(x,x)
        n>>=1
    return y


def root(x):return isqrt(x*F)


def table(data):
    assert len(data)==len(dict(data)) and all(0<=j<=M and w>0 for j,w in data)
    assert sum(w for j,w in data)==P
    return {j:w*(F//P) for j,w in sorted(data)}

def pulse():
    # Hit 1-r^i, with probability w/10^18.
    return table([
        (1, 276701158290923776),
        (3, 42327967918663744),
        (4, 200511544925982432),
        (8, 67391590333412080),
        (9, 99289677137781424),
        (15, 95221222873858944),
        (16, 6173292043469648),
        (22, 1120893402235262),
        (23, 57032604622147016),
        (32, 22404667646053360),
        (33, 8366670078993428),
        (42, 3104055838804240),
        (43, 11579692712660322),
        (54, 4029706683279407),
        (55, 2399398610770754),
        (66, 107200402299142),
        (67, 2423628521487328),
        (80, 464464164981310),
        (81, 443491722791990),
        (95, 268165363308785),
        (96, 18520140247893),
        (110, 24668387555809),
        (111, 55402738772242),
        (126, 8707500164933),
        (129, 10861800576180),
        (145, 610426372004),
        (147, 3088296265507),
        (167, 425516080062),
        (169, 143364189283),
        (188, 44247653768),
        (197, 23290517481),
        (222, 2839094687),
        (243, 291829370),
        (377, 2177753),
        (0, 98516407864598636),
    ])

def compressed():
    # Survival r^i, with probability w/10^18.
    return table([
        (0, 3153463552393032),
        (1, 5177489319306036),
        (2, 6458379774853962),
        (4, 11928090505686574),
        (5, 3831471922413512),
        (6, 13443050645388700),
        (9, 34030326347968648),
        (13, 44967915753410928),
        (17, 42408665665747640),
        (20, 41418381263215320),
        (24, 58448938884694120),
        (28, 52083827810127912),
        (32, 57842278826025640),
        (36, 51443470536877608),
        (40, 55790432916403760),
        (44, 46214925031392312),
        (48, 51782379609873776),
        (52, 40075480020697728),
        (56, 46704284793890448),
        (61, 51729456729826656),
        (67, 48686624084326136),
        (72, 28695295278312164),
        (76, 21398930057628952),
        (79, 26069634067122580),
        (85, 31406142886687388),
        (91, 24952142661203724),
        (98, 25052192316574772),
        (102, 2872590860164890),
        (107, 19661635596122080),
        (112, 3750482513618294),
        (117, 13636365433609668),
        (122, 2532186841145540),
        (127, 9268304383648948),
        (132, 1873571350505656),
        (137, 6226661946998949),
        (145, 4303759491181622),
        (153, 3388440361152287),
        (162, 2507624491790492),
        (171, 1523436961839595),
        (176, 213840332966467),
        (180, 898224885945545),
        (188, 702802710389065),
        (193, 61684889184979),
        (197, 440622537686196),
        (205, 315025222502699),
        (214, 241636686907649),
        (224, 151031630815325),
        (232, 50262476376382),
        (236, 36953467998126),
        (240, 36500285025871),
        (248, 42471829702225),
        (256, 18217375409498),
        (260, 8727055105556),
        (265, 13138428555008),
        (273, 10920253850334),
        (281, 6360952749567),
        (289, 4848816842306),
        (298, 3001384562544),
        (306, 1695600751875),
        (314, 1213119451783),
        (322, 720578033373),
        (330, 509578790824),
        (338, 294717236845),
        (346, 216659749522),
        (354, 114930853424),
        (362, 95161622571),
        (370, 40392966637),
        (378, 44648670474),
        (386, 10830941714),
        (394, 22622014791),
        (409, 10959869003),
        (417, 314598096),
        (425, 4213672718),
        (440, 1743217332),
        (448, 41908419),
        (456, 709720490),
        (471, 267306836),
        (487, 126761448),
        (502, 32209337),
        (518, 26176683),
        (533, 418017),
        (548, 5825546),
        (579, 625163),
        (609, 203688),
    ])

def arm(y):
    t=mul(D,F-y[0]); assert t*F==D*(F-y[0]) and 0<t<7*F
    z=F
    for j in range(152,0,-1):
        z=F-(-t*z//(j*F))
    # exp(t) upper tail past 152 is < 1/F.
    assert 2*7**153*F<factorial(153)
    a=[F**2//(z+1)]
    for j in range(1,M+1):
        a.append(D*sum(i*y[i]*a[j-i] for i in y if 0<i<=j)//(F*F*j))
    mass=F-sum(a)
    mom=mul(D,sum(i*w for i,w in y.items()))-sum(j*b for j,b in enumerate(a))
    print("arm omissions, units 1e-24:",mass//10**48,mom//10**48)
    assert 0<=mass<F//10**19 and 0<=mom<F//10**16
    assert D*sum(i*w for i,w in y.items())%F==0
    a[0]+=mass
    return a

def neglog(a,b):
    # log(b/a), 0<=1-a/b<=1/3
    q=R(b-a,b)
    assert 0<=3*q<=1
    return int(F*sum(q**j/j for j in range(1,162)))

L=neglog(31,32)
H=72
C=[-sum(R(comb(j,k)*(-2)**k,j*3**j) for j in range(max(1,k),H+1))
   for k in range(H+1)]
C=[int(c*F) for c in C]
C[0]+=neglog(2,3)
assert sum(abs(c) for c in C)<10*F

def price(a):
    assert sum(abs(w) for w in a)<=2*F and len(a)==M+1
    p=[pw(r,i) for i in range(M+1)]
    B=[0]*(H+1);V=0
    for i in range(M,-1,-1):
        z=F-p[i]; t=F; val=0
        for k in range(H+1):
            B[k]=a[i]+mul(B[k],p[k])
            val+=mul(C[k],mul(t,2*B[k]-a[i]))
            t=mul(t,z)
        V+=mul(a[i],mul(i*L,2*B[0]-a[i])-val)
    return V


def moments(y,n):
    Z={i:F-pw(r,i) for i in y}
    return [F]+[sum(mul(w,pw(Z[i],j)) for i,w in y.items()) for j in range(1,n+1)]

def endpoints(y,V):
    v=moments(y,12000)
    B=sum(mul(x,root(x))//j for j,x in enumerate(v) if j)
    print("price",V,"cubic partial",B,"last",v[-1])
    assert v[-1]<4*10**60
    # x_j <= x_N z_max^(j-N); geometric tail by exponent one.
    z=F-pw(r,max(y))
    tail=mul(v[-1]+10**30,root(v[-1]+10**30)+10**30)*F//((len(v)-1)*(F-z-10**30))+10**30
    print("tail",tail)
    for d in (LOW,HIGH):
        A=4*mul(D,root(D*F//d))//3
        print("score units 1e-18",(V-mul(A,B))//10**54,(V-mul(A,B+tail))//10**54)
        # Allow 1e-17, exceeding both the arm omission and arithmetic costs (§6).
        if d == LOW:
            assert V-mul(A,B)+10**55 < -54*10**59
        else:
            assert d == HIGH and V-mul(A,B+tail)-10**55 > 4*10**57
    return v


raw=[
    (1, 4291990799, 4291995953),
    (2, 2672612650, 2672628638),
    (3, 1918211014, 1918231269),
    (4, 1483542034, 1483563738),
    (5, 1201681240, 1201703210),
    (6, 1004597915, 1004619648),
    (7, 859379518, 859400799),
    (8, 748164749, 748185482),
    (9, 660425575, 660445728),
    (10, 589556762, 589576345),
    (11, 531206653, 531225681),
    (12, 482393103, 482411621),
    (13, 441005153, 441023172),
    (14, 405507392, 405524968),
    (15, 374756944, 374774104),
    (16, 347885910, 347902665),
    (17, 324223725, 324240101),
    (18, 303244371, 303260390),
    (19, 284529544, 284545249),
    (20, 267742594, 267757998),
    (21, 252609629, 252624746),
    (22, 238905634, 238920480),
    (23, 226444099, 226458686),
    (24, 215069162, 215083507),
    (25, 204649616, 204663731),
    (26, 195074250, 195088147),
    (27, 186248196, 186261909),
    (28, 178090090, 178103623),
    (29, 170529736, 170543097),
    (30, 163506280, 163519479),
    (31, 156966722, 156979769),
    (32, 150864698, 150877598),
    (33, 145159482, 145172237),
    (34, 139815152, 139827778),
    (35, 134799930, 134812431),
    (36, 130085589, 130097968),
    (40, 113772146, 113784100),
    (45, 97791697, 97803188),
    (50, 85291719, 85302880),
    (56, 73520481, 73531302),
    (63, 62909835, 62920342),
    (70, 54653010, 54663295),
    (78, 47241415, 47251471),
    (87, 40730540, 40740440),
    (97, 35093645, 35103437),
    (108, 30259228, 30268957),
    (120, 26136502, 26146253),
    (134, 22394065, 22403882),
    (149, 19281100, 19291032),
    (166, 16538055, 16548190),
    (185, 14163760, 14174097),
    (206, 12132591, 12143214),
    (229, 10407539, 10418544),
    (255, 8897102, 8908531),
    (284, 7596529, 7608489),
    (316, 6488867, 6501380),
    (351, 5551709, 5564888),
    (390, 4743313, 4757268),
    (433, 4053588, 4068418),
    (481, 3458161, 3473982),
    (534, 2950144, 2967069),
    (593, 2513369, 2531497),
    (659, 2136767, 2156236),
    (732, 1816038, 1836979),
    (813, 1542021, 1564560),
    (903, 1307705, 1332050),
    (1003, 1107480, 1133863),
    (1114, 936662, 965272),
    (1237, 791162, 822218),
    (1374, 666603, 700379),
    (1526, 560426, 597182),
    (1593, 521564, 559642),
]


def probe(p,a,n):
    # Response coefficients to insertion of an atom p. No signed high derivatives.
    resp=[0]*(n+1)
    for i,ai in a.items():
        A=pw(r,i)
        for j,aj in a.items():
            B=pw(r,j)
            # U(A(1-p),B), U(A,B(1-p)), U(A,B).
            def obs(P,Q):
                Y=(F-P)*Q
                return F*Y//(P*F+Y)
            u=obs(mul(A,F-p),B)
            v=obs(A,mul(B,F-p))
            z=obs(A,B)
            x=y=t=mul(ai,aj)
            for k in range(1,n+1):
                x=mul(x,u);y=mul(y,v);t=mul(t,z)
                resp[k]+=x+y-2*t
    return [0]+[R(resp[k],k*F) for k in range(1,n+1)]

def spd(A):
    # Floor the lower-triangle entries after multiplying by a common
    # denominator, with one matrix dimension of diagonal safety per step.
    n=len(A); B=10**20
    U=[[int(B*A[i][j]) for j in range(i+1)] for i in range(n)]
    for i in range(n):U[i][i]-=n
    for k in range(n):
        p=U[k][k]; assert p>0
        for i in range(k+1,n):
            for j in range(k+1,i+1):U[i][j]-=U[i][k]*U[j][k]//p
            U[i][i]-=n
    print("minimum elimination pivot, units 1e-12",min(U[i][i] for i in range(n))//10**8)

def spectral(a):
    # Generate two columns for B-K and a 2 by 2 majorant of its probe table.
    n=62; tau=R(806,10000); beta=R(1280036,100000)
    W=[0]+[R(next(u for k,l,u in reversed(raw) if k<=s),10**10) for s in range(1,n+2)]
    la=[beta*x-tau for x in W]
    assert min(la[1:-1])>0 and la[-1]<0
    probes=[R(31,100),R(78,100)]
    H=132
    def L(i,k):return R(comb(i-1,k-1),2**i) if 0<k<=i else R(0)
    def T(i,k):return L(i,k)-L(i,k+1)
    def B(i,j):
        g0=sum(L(i,2*k)*L(j,2*k)/k for k in range(1,min(i,j)//2+1))
        g1=sum(T(i,2*k)*T(j,2*k) for k in range(min(i,j)//2+1))
        return R(16,100)*(R(int(i==j),i)+g1)+R(84,100)*g0
    def base(i,p):
        P=p/(2-p)
        g0=sum(L(i,2*k)*P**(2*k)/k for k in range(1,i//2+1))
        g1=sum(T(i,2*k)*((1-P)*P**(2*k)-int(k==0)) for k in range(i//2+1))
        return R(16,100)*(p**i/i+g1)+R(84,100)*g0
    R1=[]
    for p in probes:
        v=probe(int(p*F),a,H)
        R1.append([0]+[R(int(10**17*(base(i,p)-v[i])),10**17) for i in range(1,H+1)])
    T0=[[sum(p**i*g[i] for i in range(1,H+1)) for g in R1] for p in probes]
    b=(T0[0][1]+T0[1][0])/2
    A=T0[0][0]+R(2,10**4);C=T0[1][1]+R(2,10**4)
    A,b,C=[R(int(x*10**15),10**15) for x in [A,b,C]]
    print("probe Gram with ridge, units 1e-15",tuple(int(x*10**15) for x in [A,b,C]))
    assert A>0 and A*C>b*b
    assert abs(T0[0][1]-T0[1][0])<R(1,10**11)
    def pay(i,j):
        x,y=R1[0][i],R1[1][i];z,t=R1[0][j],R1[1][j]
        return (C*x*z-b*(x*t+y*z)+A*y*t)/(A*C-b*b)
    def test(i,j):
        budget=R(int(i==j),i)*((R(925,1000)-tau)/la[i]-R(1,10**4))
        return budget-B(i,j)+pay(i,j)
    spd([[test(i,j) for j in range(1,i+1)] for i in range(1,n+1)])

def posterior(a):
    vals=[]
    for i,ai in a.items():
        A=pw(r,i)
        for j,aj in a.items():
            X=(F-A)*pw(r,j)
            p=F*X//(A*F+X)
            vals.append((mul(ai,aj),p))
    return vals


def profile(a,S):
    p=posterior(a)
    # Dyadic powers for all sample orders; combine them as needed
    h=max(S).bit_length()
    t={k:0 for k in S}
    for a0,z in p:
        powers=[z]
        for _ in range(h-1):powers.append(mul(powers[-1],powers[-1]))
        for s in S:
            k=s; x=a0
            while k:
                i=(k&-k).bit_length()-1
                x=mul(x,powers[i])
                k-=1<<i
            t[s]+=x
    return t

def check_residual(a,y):
    S=sorted({k for k,_,_ in raw}|{i*(1<<d) for d in range(11) for i in range(1,70)})
    t=profile(a,S)
    err={}
    for j in S:
        h=sum(mul(w,pw(F-pw(r,i),j)) for i,w in y.items())
        err[j]=abs(mul(t[j],t[j])-h)
    print("residual support",len(S),max(err.values()),"t_N",t[65536])
    assert max(err.values())<237*10**58 and t[65536]<11*10**64
    assert sum(mul(w,pw(F-pw(r,i),65536)) for i,w in y.items())<17*10**59
    for k,l,u in raw:
        margin=min(t[k]-l*(F//10**10),u*(F//10**10)-t[k])
        assert margin>0 and margin**2>k*(35*10**63)**2
    assert len(raw)==72 and raw[-1][0]==1593
    ri=R(31,32)
    ma=sum(R(w,F)*ri**i for i,w in a.items())
    mi=sum(R(w,F)/ri**i for i,w in a.items())
    assert 1+ma*(mi-1)<5
    assert sum(R(w,F)*(ri**i+ri**(-i)-2) for i,w in y.items()) < R(21,100)
    assert sum(R(w,F)*(1-ri**i) for i,w in y.items())<R(19,100)
    assert sum(R(w,F)*(1-ri**i)**2 for i,w in y.items())<R(72,1000)
    assert sum(R(w,F)*(1-ri**i) for i,w in y.items())>R(184,1000)
    u=lambda j: R(next(v for k,l,v in reversed(raw) if k<=j),10**10)
    assert sum(u(j)**2 for j in range(2,1594))+4*u(1593)<R(21,100)
    assert u(1)<R(43,100)
    print("moment box",len(raw),"passed")

def discrepancy():
    y=pulse(); m=moments(y,1593)
    s=R(0)
    for j in range(1,1594):
        k=next(i for i,(p,l,u) in enumerate(raw) if p>=j)
        p,l,u=raw[k]
        if p!=j:
            a,aa,ab=raw[k-1]; b,ba,bb=raw[k-2]
            u=R((p-j)*ab+(j-a)*u,p-a)
            l=max(l,aa+(j-a)*R(aa-bb,a-b))
            if k+1<len(raw):
                f,fa,fb=raw[k+1]
                l=max(l,raw[k][1]+(p-j)*R(raw[k][1]-fb,f-p))
        e=max(u**2*R(1,10**20)-R(m[j],F),R(m[j],F)-l**2*R(1,10**20))
        s+=e**2/j
        assert 0<=l<=u<=10**10
    print("squared warning discrepancy to 1593, units 1e-18",int(s*10**18))
    assert s<R(106,10**8)**2
    assert R(m[1593],F)<R(4,10**9)

if __name__=="__main__":
    y=pulse();a=arm(y)
    # In a release checkout additionally check the exact order and all endpoints.
    from pathlib import Path
    import re
    data=Path(__file__).resolve().parent.parent.parent.parent.parent/"lean/lean-4.34.1/Response/SATSign/OrbitData.lean"
    if data.is_file():
        vals=data.read_text(encoding="utf-8").split("def orbitRows :",1)[1].split("]",1)[0]
        assert raw==[tuple(map(int,x)) for x in re.findall(r"\((\d+),\s*(\d+),\s*(\d+)\)",vals)]
        print("SATSign.orbitRows matched",len(raw))
    assert sorted(set(k for k,_,_ in raw))==[k for k,_,_ in raw]
    assert [k for k,_,_ in raw][:36]==list(range(1,37))
    assert all(raw[i-1][2]>=raw[i][2] for i in range(1,len(raw)))
    assert (R(31,32)**max(y))>R(6,10**6)
    assert y[0]*100>9*F and len(y)==35
    assert sum(i*w for i,w in y.items())<16*F
    V=price(a)
    a0=compressed()
    eps=price([x-a0.get(i,0) for i,x in enumerate(a)])
    print("squared compression distance",eps)
    assert 0<eps<2*10**44
    endpoints(y,V)
    check_residual(a0,y)
    discrepancy()
    spectral(a0)
    print('PASS: geometric scalar branch checks')
