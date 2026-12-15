"""Exact moment-dual comparison. No third-party package.
Run without -O. Input box: verify_transverse.py, 060715624fd43d8bd3e348b4a06ea5cfaffc028d."""
from math import comb
from fractions import Fraction as Q

assert __debug__

def add(*p):
    return [sum(x[i] for x in p if i<len(x)) for i in range(max(map(len,p)))]
def mul(*p):
    r=[1]
    for a in p:
        t=[0]*(len(a)+len(r)-1)
        for i,v in enumerate(a):
            for j,w in enumerate(r):
                t[i+j]+=v*w
        r=t
    return r
def power(p,k):
    return mul(*([p]*k))
def positive(p,L,H,depth=0):
    # Bernstein coefficients up to a positive binomial normalization
    n=len(p)-1
    r=add(*(mul([v],power([L,H],i),power([1,1],n-i)) for i,v in enumerate(p)))
    if min(r)>=0:return
    assert depth<10,(L,H,min(r))
    M=(L+H)*Q(1,2)
    positive(p,L,M,depth+1);positive(p,M,H,depth+1)
def cleared(parts):
    # Sum of P_i/(1+s_i*u)^3 or ^4, keeping the largest power
    # for each slope in a common denominator.
    slopes={}
    for s,j,p in parts:slopes[s]=max(j,slopes.get(s,0))
    return add(*(mul(p,*(power([1,v],k-j*(v==s)) for v,k in slopes.items())) for s,j,p in parts))
def inclarge():
    # u>=2.7, with z=uD. Split z<=2.7 and z>=2.7.
    w=Q(27,10)
    base=[(s,3,[c]) for s,c in co]
    positive(cleared(base+[(0,0,[-1/(1+w)**3])]),0,w)
    p=cleared(base+[(1,3,[-1])])
    r=add(*(mul([v],power([w,1],i)) for i,v in enumerate(p)))
    assert min(r)>=0
def rem():
    # Hermite nodes 1/3,1/3,1,d. Bound positive decreasing
    # magnitudes from the appropriate grid corners.
    def val(i,j,s):
        a,b,c=3*s*D*D, s*D*D,s*D*D
        l,m,n=a+i*D,b+i*D,c+i*j
        # q=(a/l,a/l,b/m,c/n)
        # prod(q) * ((sum q)^2 + sum q^2) / s^3
        h=a*m*n;k=b*l*n;z=c*l*m
        return (a*a*b*c*((2*h+k+z)**2+2*h*h+k*k+z*z),
                l*l*m*n*(l*m*n)**2*s**3)
    D=80
    for i in range(27*D//10):
        for j in range(D):
            (a,b),(c,d),(e,f)=val(i+1,j+1,1),val(i,j,2),val(i+1,j+1,4)
            assert 252*a*d*f+73*e*b*d>=224*c*b*f,(i,j)
def incsmall():
    # Average the Hermite polynomial and test all four
    # corners of the two-moment interval, 0<=u<=2.7.
    t=Q(1,3)
    for mu in [Q(6330,10000),Q(6332,10000)]:
        for nu in [Q(5071,10000),Q(5074,10000)]:
            a=(nu-2*t*mu+t*t)/(1-t)**2
            b=mu-t-a*(1-t)
            parts=[(1,3,[-1])]
            for s,c in co:
                parts.append((s*t,3,[c*(1-a)]))
                parts.append((s*t,4,[0,-3*c*b*s]))
                parts.append((s,3,[c*a]))
            positive(cleared(parts),0,Q(27,10))
co=[(Q(1),Q(252,100)),(Q(1,2),-Q(224,100)),(Q(1,4),Q(73,100))]
inclarge();incsmall();rem()
print("Hermite envelopes: passed")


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
    [40,113772146,113784100],
    [45,97791697,97803188],
    [50,85291719,85302880],
    [56,73520481,73531302],
    [63,62909835,62920342],
    [70,54653010,54663295],
    [78,47241415,47251471],
    [87,40730540,40740440],
    [97,35093645,35103437],
    [108,30259228,30268957],
    [120,26136502,26146253],
    [134,22394065,22403882],
    [149,19281100,19291032],
    [166,16538055,16548190],
    [185,14163760,14174097],
    [206,12132591,12143214],
    [229,10407539,10418544],
    [255,8897102,8908531],
    [284,7596529,7608489],
    [316,6488867,6501380],
    [351,5551709,5564888],
    [390,4743313,4757268],
    [433,4053588,4068418],
    [481,3458161,3473982],
    [534,2950144,2967069],
    [593,2513369,2531497],
    [659,2136767,2156236],
    [732,1816038,1836979],
    [813,1542021,1564560],
    [903,1307705,1332050],
    [1003,1107480,1133863],
    [1114,936662,965272],
    [1237,791162,822218],
    [1374,666603,700379],
    [1526,560426,597182],
    [1593,521564,559642],
]


from math import factorial
import bisect
def run(raw,J=68,N=180):
    orders=[n for n,a,b in raw]
    l=[1]+[Q(raw[bisect.bisect_left(orders,k)][1],10**10) for k in range(1,N+1)]
    h=[1]+[Q(raw[bisect.bisect_right(orders,k)-1][2],10**10) for k in range(1,N+1)]
    lamL,lamH=Q(640017,100000),Q(640018,100000)
    def expm(x,n):
        return sum((-x)**i/factorial(i) for i in range(n+1))
    assert 2*lamH<Q(12801,1000)
    assert expm(lamL*l[1]**2,20)<=Q(308,1000)
    assert expm(lamH*h[2]**2,21)>=Q(6330,10000)
    assert expm(lamL*l[2]**2,20)<=Q(6332,10000)
    assert 2*l[2]**2>h[3]**2
    assert expm(lamH*(2*h[2]**2-l[3]**2),21)>=Q(5071,10000)
    assert expm(lamL*(2*l[2]**2-h[3]**2),20)<=Q(5074,10000)
    # Each cumulative negative-binomial probability belongs to [0,1].
    def negative_binom(s,r):
        w=s**r
        terms=[Q(0)]*r+[w]
        for i in range(r,N):
            w=w*i*(1-s)/(i-r+1)
            terms.append(w)
        return terms+[1-sum(terms)]
    ys=[[negative_binom(s,r) for r in range(1,J+3)] for s,_ in co]
    upper=[]
    for j in range(J):
        part=sum(h[1:j+2])-(j+1)*l[j+2]
        coeff=Q(0)
        for (_,sgn),mom in zip(co,ys):
            a=j+1;b=comb(j+2,2)
            r=[sgn*((1+a+b)*x-(a+2*b)*y+b*z) for x,y,z in zip(*mom[j:j+3])]
            lower=sum(v*(L if v>0 else H) for v,L,H in zip(r,l,h))
            # The unexpanded tails use different probability mixtures.
            lower+=h[-1]*sum(min(0,g*sgn)*w[-1] for g,w in zip([1+a+b,-a-2*b,b],mom[j:j+3]))
            coeff+=min(sgn-lower,max(0,sgn))
        # upper on E A, node width tested separately
        alpha=Q(308,1000)
        up=part+alpha*max(0,coeff)
        upper.append(up*h[j+2])
    upper.append((4+alpha*Q(325,100))*h[J+2])
    # upper bounds on S h(x) / h(x)
    B=[int((x*10**9).__ceil__()) for x in upper]
    pol=[B[0]]+[y-x for x,y in zip(B,B[1:])]
    d=len(pol)-1
    coeffs=[sum(Q(pol[i]*comb(k,i),comb(d,i)) for i in range(k+1)) for k in range(d+1)]
    print('initial max Bernstein',float(max(coeffs)*Q(12801,10**12)))
    def split(r,depth):
        if depth==0:return max(r)
        a=[r[0]];b=[r[-1]]
        while len(r)>1:
            r=[(x+y)/2 for x,y in zip(r,r[1:])]
            a.append(r[0]);b.append(r[-1])
        return max(split(a,depth-1),split(b[::-1],depth-1))
    q=split(coeffs,3)*Q(12801,10**12)
    print('after splitting',float(q))
    print('upper',B)
    assert q<Q(974,1000)
run(raw)

