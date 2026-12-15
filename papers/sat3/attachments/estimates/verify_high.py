"""North VIII. High-M, large-kappa posterior exclusion for random 3-SAT.
See HIGH-POSTERIOR.md. Use with North VII verify_fine.py and South's
verify_null_arm.py, verify_middle.py (9bac43c8). Assertions must be on.
Python 3, numpy, scipy, python-flint; no reduced-precision BLAS/fast-math.
"""
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import cholesky
from verify_middle import S,T,s,t,lo,hi,law
from verify_null_arm import pxraw
from verify_fine import matrix,proxy
from math import factorial
r=np.repeat((1./np.sqrt(s*(s-1))),T)
h0=hi[1];l0=lo[1]
nL2=lo[s[:,None]+t].reshape(-1)**2
n=hi[s[:,None]+t].reshape(-1)
pc=np.broadcast_to(hi[t+1],(S,T)).reshape(-1)
u,v,_c,_,_,mass=law()
def vpower():
    q=np.ones_like(v)
    a=[]
    for i in t:
        a.append(float(mass@(_c*q)))
        q*=v
    return np.array(a)
k0=vpower()-.000028
assert np.min(k0)>0
# The trial support below is never trusted as a constraint.
p0=np.array(pxraw,dtype=float)*1e-14
z0,p=p0.T
i,j=np.tril_indices(len(z0))
zp=z0[i]*z0[j]
zw0=zp*p[i]*p[j]*np.where(i==j,1.,2.)
ZP=zp[:,None]**t
ll=12.80036/np.sqrt(1-zp)
xy=np.unique(np.r_[np.linspace(0.,1.,181),1-np.geomspace(1.e-8,.15,45)])
phi0=np.sqrt(1-xy)/(1+np.sqrt(1-xy))
MX=xy[:,None]**(s-1)

def tangent(k):
    from fractions import Fraction
    x=Fraction(-k,100)
    assert -1<x<0
    L=sum(x**i/factorial(i) for i in range(40))
    U=L+x**40/factorial(40)
    def div(lo,hi):return hi/x,lo/x
    f,F=div(L-1,U-1); g,G=div(f-1,F-1)
    p,P=div(L-F,U-f); q,Q=div(p-G,P-g)
    assert min(f,g,p,q)>0
    b=float(Q/p)+1.e-10; eta=6.40018*float(G-f*q/P)+1.e-10
    assert b>Q/p and eta>Fraction(640018,100000)*(G-f*q/P)
    return eta,b
def weightcut(ml,mh,J=90):
    l=6.40017
    js=np.arange(1,J+1)
    w0=1.-1./js
    p0=np.ones(J)
    for count in range(1,J):
        p0[count:]*=w0[count:]
    rhoU=np.minimum(6.40018*(h0**2-ml**2),
           6.40018*h0**2*p0/js)+1e-11
    hp=1-2*l0+1e-11;hm=1-2*h0
    u=rhoU
    p=1-u*(.5-u*(1/6-u*(1/24-u*(1/120-u/720))))
    q=1-u*(1-u*(.5-u*(1/6-u*(1/24-u/120))))
    w=np.c_[hm*p,q[:,None]*.802*k0[1:]]*l-1e-10
    assert w.min()>0 and w.max()<1 and w.sum(1).max()<5
    # B = mat @ y + shift 
    shift=(w*(np.r_[lo[1:T+1]**2,nL2[:(J-1)*T]]-
              n[:J*T]**2).reshape(J,T)).sum(1)-1e-10
    errs=(w*(np.r_[hi[1:T+1]**2-lo[1:T+1]**2,(n*n-nL2)[:(J-1)*T]]+
             (n*n-nL2)[:J*T]).reshape(J,T)).sum(1)+2e-10
    mat=np.zeros((J,S,T))
    for j in range(J):
        mat[j,j]=-w[j]
        if j:mat[j,j-1]=w[j]
    mat=mat.reshape(J,-1)
    rho=l*(l0*l0-mh*mh)
    p1=rho*(1-rho*(.5-rho*(1/6-rho/24)))-1e-10
    assert .05<p1<.3 and 0<errs.min() and errs.max()<.001
    m0=(ml+mh)/2
    def D(Y):
        B=mat@Y+shift
        var=B[0]+.5*p1*B[1]+(B[1:]@B[1:]-errs[1:]@errs[1:])/hp
        var+=m0-h0+(Y[0]+nL2[0]-m0*m0-((mh-ml)/2)**2)/(2*m0)
        grad=mat[0]+.5*p1*mat[1]+(2/hp)*B[1:]@mat[1:]
        grad[0]+=1/(2*m0)
        return var,grad
    return D,mat[1:]/r/np.sqrt(hp)

def objective(Q,eta,b,ml,mh,beta,gamma):
    D,H=weightcut(ml,mh)
    A=2/3-b
    def f(Y):
        mc=np.sqrt(n*n+Y)
        G=Q@(r*Y)
        val=eta*((r*Y)@G)-np.sum(r*r*(A*mc+(A-1/3)*n)*(mc-n)**2)
        grad=r*(2*eta*G-r*(mc-n)*(3*A*mc-b*n)/(2*mc))
        d,g=D(Y)
        return val-beta*gamma*d,grad-beta*gamma*g
    return f,H

def fit(f,m0,beta,steps=12,pr=False):
    def collect(idx):
        return (MX[idx].T@(zw0[:,None]*ZP)).ravel()-nL2, np.sum(zw0*ll*phi0[idx])
    start=1.-(h0*h0-m0*m0)*(1-zp)/(zw0@(1-zp))
    Y,kp=collect(np.argmin(abs(start[:,None]-xy),axis=1))
    for i in range(steps):
        val,G=f(Y)
        benefit=ZP@(G.reshape(S,T)/beta).T@MX.T+ll[:,None]*phi0
        l,h=-100.,100.
        for _ in range(30):
            rho=(l+h)/2
            ids=np.argmax(benefit-rho*xy,axis=1)
            if zw0@xy[ids]>m0*m0:l=rho
            else:h=rho
        yl,kl=collect(np.argmax(benefit-l*xy,axis=1))
        yh,kh=collect(np.argmax(benefit-h*xy,axis=1))
        a=np.clip((m0*m0-nL2[0]-yh[0])/(yl[0]-yh[0]+1e-30),0,1)
        step=a*yl+(1-a)*yh-Y
        stepk=a*kl+(1-a)*kh-kp
        # damped line search
        gain=G@step/beta+stepk
        loss=(G-f(Y+step)[1])@step/beta
        w=min(1.,max(0.,gain/(loss+1e-20))) if loss>0 else .5
        Y+=w*step;kp+=w*stepk
    Y=np.maximum(Y,0.)
    Y[0]=m0*m0-nL2[0]
    if pr:print("fit",val/beta+kp,gain,l,h)
    return Y,rho

def caps(ml,mh):
    nodes=[2,5,10,20,40,80]
    rates=([mh,.361,.32,.287,.27,.262] if ml<.40299
           else [mh,.361,.310,.262,.232,.218])
    if ml<.39299: rates=[mh,.361,.323,.293,.277,.270]
    a=np.interp(s,nodes,rates)
    return np.minimum(np.repeat(a,T),pc)+1.e-11

def psdprice(Q,eta,b,beta,gamma,H,Y,ml,mh,debug=False):
    mc=np.sqrt(n*n+Y)
    A=2/3-b
    def D(u):
        return (A*(u+.5*mc)-b*n*n/(2*mc))/(eta*(u+mc)**2)
    mH=np.sqrt(caps(ml,mh)**2+n*n-nL2)
    d=np.minimum(D(mH),D(n))-1e-8
    assert np.min(n)>.002 and mc.max()<.52 and mH.max()<.46
    assert np.min(d)>0. and d.max()<650. and H.shape[0]==89
    assert np.max(np.count_nonzero(H,axis=0))<=2 and abs(H).max()<300
    A0=np.diag(d)-Q+(beta*gamma/eta)*(H.T@H)
    assert np.array_equal(A0,A0.T)
    i=np.array([0,T])
    j=np.delete(np.arange(S*T),i)
    S0=A0[i,:][:,i]
    P=A0[j,:][:,i]
    T0=A0[j,:][:,j]
    sc=np.sqrt(np.diag(T0))
    M=T0/sc[:,None]/sc
    L=cholesky(M-3e-6*np.eye(len(M)))
    from scipy.linalg import solve_triangular
    U=solve_triangular(L.T,P/sc[:,None],lower=True)
    J=S0-U.T@U-.0005*np.eye(2)
    # Certify the *full* finite inequality; no accuracy demanded of the Schur proposal.
    assert np.max(abs(J))<2 and J[0,1]==J[1,0]
    A0[np.ix_(i,i)]-=J
    h=np.maximum(1.,np.sqrt(np.maximum(0.,A0.diagonal())))
    M=A0/h[:,None]/h
    assert abs(M).max()<2
    M[np.diag_indices(len(M))]-=1.e-6
    L=cholesky(M)
    residual=L.T@L
    assert np.max(residual.diagonal())<2
    assert np.max(np.sum(np.abs(residual-M),axis=1))<1.e-8
    P0=(ml*ml-n[0]**2-Y[0])*r[0];Q0=(mh*mh-nL2[0]-Y[0])*r[0]
    P1=((ml*ml/h0)**2-n[T]**2-Y[T])*r[T]
    Q1=((mh-(l0-mh)**2/(1-l0))**2-nL2[T]-Y[T])*r[T]
    d0=max(abs(P0),abs(Q0))+1.e-10;d1=max(abs(P1),abs(Q1))+1.e-10
    loss=max(0,-J[0,0])*d0*d0+2*abs(J[0,1])*d0*d1+max(0,-J[1,1])*d1*d1
    if debug:print("PSD J",J,"d",d0,d1,"loss",eta*loss/beta)
    return eta*loss,J

# Verified univariate majorant, with a freely proposed polynomial.
js=np.r_[1:9,10,12,16,24,36,56,70,108,166,255,390]
def geom(x,j):
    q=np.empty((j+1,len(x)))
    q[0]=1.
    for h in range(j):q[h+1]=q[h]*x
    return q.T
def values(c,z,m=800):
    # z=1 can occur only as the last point; use Jensen there.
    assert np.all(c>=0.) and c.sum()<100
    assert z.min()>=0 and z.max()<=1
    x=np.arange(m+1,dtype=float)/m
    h=geom(1-x*x,S)[:,1:]
    a=np.sqrt(1-z)
    U=geom(z,T-1)@c.T
    G2=12.80036/(1+a)+U.sum(1)
    b=12.80036/np.maximum(a,1.e-4)
    assert np.all((z==1)|(a>.0001))
    G1=(b[:,None]*(x/(1+x))+U@h.T).max(1)
    G1+=(b+U@(s-1))/(4*m*m)
    G1[z==1.]=np.inf
    return G1,G2
def majorant(c,debug=False):
    c=np.maximum(c,0.)
    z=np.r_[np.linspace(0,.96,601),1.-np.geomspace(1.e-7,.04,260),1.]
    def split(z):
        z=np.unique(z)
        A,B=values(c,z);w=A-B
        i=np.where((w[:-1]<0)!=(w[1:]<0))[0]
        if len(i)==0:return z
        l,r=z[i],z[i+1]
        for j in range(18):
            m=(l+r)/2
            a,b=values(c,m)
            side=(a<b)==(w[i]<0)
            l,r=np.where(side,m,l),np.where(side,r,m)
        return np.unique(np.r_[z,l,r])
    z=split(z)
    H=np.minimum(*values(c,z))
    U=geom(z,js[-1])[:,js-1]
    l=lo[js]**2; u=hi[js]**2
    assert min(lo[js])>0
    zp=split(np.r_[1-.999**np.arange(12001),1.])
    assert zp[0]==0 and zp[-1]==1 and np.all(np.diff(zp)>0)
    assert np.max(np.diff(zp))<.001009
    V=geom(zp,js[-1])
    G1,G2=values(c,zp)
    V0=V[:,js-1]
    D=np.minimum(G1,G2)
    for iteration in range(6):
        for method in ['highs-ipm','highs-ds']:
            sol=linprog(np.r_[u,-l]*100,-np.c_[U,-U],-H,bounds=(0,400),method=method)
            if sol.success:break
        assert sol.success
        w=sol.x[:len(js)]-sol.x[len(js):]
        assert abs(w).max()<401
        F=V0@w
        mask=(D-F)>2.e-5
        if not np.any(mask):break
        i=np.where(mask)[0]
        i=i[np.argsort((D-F)[i])[-50:]]
        U=np.vstack([U,V0[i]]); H=np.r_[H,D[i]]
    B=V[1:,js[2:]-3]@(np.maximum(w[2:],0.)*(js[2:]-1)*(js[2:]-2))
    def both(x):
        y=x-F
        return np.maximum(y[:-1],y[1:])
    diff=np.minimum(both(G1),both(G2))+np.diff(zp)**2*B/8
    err=max(0.,diff.max())+1.e-6
    val=np.sum(np.maximum(l*w,u*w))+err*u[0]
    if debug:print("LP",round(sol.fun/100,7),round(err,7),round(zp[diff.argmax()],7))
    return val

def certify(K,R,ml,mh,beta,gamma,k,debug=False):
    # ml,mh are rounded out first. Caps are for the original interval.
    ml-=1.e-12; mh+=1.e-12
    assert .3899<ml<mh<.413 and mh-ml<.00101
    assert .00039<beta<.00121 and 8<=gamma<=17
    m0=(ml+mh)/2
    eta,b=tangent(k)
    Q,E0=proxy(K,R,eta,b,.27)
    f,H=objective(Q,eta,b,ml,mh,beta,gamma)
    Y,rho=fit(f,m0,beta)
    assert min(Y)>=0 and max(Y)<.19 and abs(rho)<30
    assert np.sum(abs(Y*r))<1. and np.sum(Y)<39.
    val,G=f(Y)
    loss,J=psdprice(Q,eta,b,beta,gamma,H,Y,ml,mh,debug)
    g=G/beta
    g[0]-=rho
    assert np.sum(abs(g))<100
    total=majorant(g.reshape(S,T),debug)
    total+=(val+E0+loss)/beta
    total-=np.sum(g*Y+np.minimum(g*n**2,g*nL2))
    total+=max(rho*(ml**2-n[0]**2-Y[0]),rho*(mh**2-nL2[0]-Y[0]))
    return total+.00025

if __name__=="__main__":
    K,R=matrix()
    worst=-1.e5
    for j in range(1560,1572):
        bound=certify(K,R,j/4000,(j+1)/4000,.0004,11,70)
        print(j,"/4000",round(bound,7),flush=True)
        worst=max(worst,bound)
        assert bound<.74
    for j in range(393,411):
        prices= ((.0004,11,70) if j<395 else
                 (.0005,10,75) if j<400 else
                 (.00085,13,80) if j<403 else
                 (.00115,16,80))
        bound=certify(K,R,j/1000,(j+1)/1000,*prices)
        print(j,round(bound,7),flush=True)
        worst=max(worst,bound)
        assert bound<.74
    print("maximum with pad",worst)
