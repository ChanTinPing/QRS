"""Integer-only scalar witnesses for SATDotNorthSignedScalar.
Inputs: an integer matrix already decoded to three products, center and
weights; row box data including price scaled to denominator Y**2."""
from math import isqrt
G=10**9
B=373913589
Y=10**12
def up(a,b):
    assert b>0
    return -(-a//b)

def packet(n,v,price,row,tot,dif,t,lo,hi,p,r):
    assert n>0 and v>0 and 0<=lo<=t<=hi and lo<hi
    assert 0<=p and 0<=r and (p>0)==(t<hi) and (r>0)==(lo<t)
    def root(y): return isqrt(n*n+y*Y)
    m=root(t)
    fix=up(3*G*v*(row-price)*t-((2*G-3*B)*m+(G-3*B)*n)*(m-n)**2,3*G*v*Y)
    def side(sign,w,d):
        if d==0:return 0,[t]
        u=m if sign>0 else m+1
        g=sign*((2*row-price)*(2*v*G*u)-Y*(u-n)*((2*G-3*B)*u-B*n))
        h=2*v*Y*G*u
        a=tot+sign*dif
        b=2*Y*w
        def one(q,x):
            k=Y*((2*G-3*B)*(2*x+m)*m-3*B*n*n)
            l=6*G*m*(x+m+2)**2*v
            assert k>=0
            return max(0,up(q*g,h),up(q*g*b*l+q*q*h*(a*l-k*b),h*b*l))
        def steps(j):
            radii=[d*i//j for i in range(j+1)]
            pts=[t+sign*q for q in radii]
            xs=list(map(root,pts))
            fee=max(one(radii[i+1],xs[k]) for i in range(j) for k in [i,i+1])
            return fee,pts
        ans=steps(1)
        if g<0 and ans[0]:
            alt=steps(16)
            if alt[0]<ans[0]:return alt
        return ans
    P,ps=side(1,p,hi-t)
    M,ms=side(-1,r,t-lo)
    # Coalesce uniform pieces exactly when the saved upper bound covers
    # the larger segment; the checker still sees both sqrt brackets.
    def simplify(qs,sign,wr):
        if len(qs)<=2:return qs
        u=m if sign>0 else m+1
        g=sign*((2*row-price)*(2*v*G*u)-Y*(u-n)*((2*G-3*B)*u-B*n))
        h=2*v*Y*G*u
        a=tot+sign*dif
        b=2*Y*wr
        cost=max(M,P)
        def ok(src,dest):
            q=abs(dest-t)
            if q*g>cost*h:return False
            for x in [root(src),root(dest)]:
                k=Y*((2*G-3*B)*(2*x+m)*m-3*B*n*n)
                l=6*G*m*(x+m+2)**2*v
                if k<0 or (q*q*a*h-(cost*h-q*g)*b)*l>q*q*k*h*b:return False
            return True
        tails=[[qs[-1]]]
        for x in reversed(qs[:-1]):
            nxt=min((ls for ls in tails if ok(x,ls[0])),key=len)
            tails.append([x]+nxt)
        return tails[-1]
    ms=simplify(ms,-1,r);ps=simplify(ps,1,p)
    pts=ms[::-1]+ps[1:]
    xs=list(map(root,pts))
    return (fix,max(M,P),m,pts,xs)

