"""3-SAT North VII: sharper null-end diagonals.
Import matrix() as K, data = matrix(), then
Q, additive_error = proxy(K,data,eta,b,mcap)
where eta=6.40018*a, b are XXVIII upper tangent constants, and
mcap is a proved upper bound for m_(s,0) at s>=98.
Requires South XXVII-XXVIII verify_middle.py, verify_null_arm.py.
"""
import numpy as np
from verify_middle import law,series,powers,S,T,s,t,rt,hi,LD
B=np.array([2,4,8,15,26,40,62,98])
B0=np.searchsorted(B,s,side="right")-1
def matrix():
    assert (S,T)==(96,26)
    assert np.finfo(LD).eps<=2.**-63 and np.finfo(float).eps==2.**-52
    u,v,c,ic,w,mass=law()
    assert np.min(w)>7e-11 and mass@(1/w)<4.3
    K=np.zeros((S*S,T*T))
    R=np.zeros((S+1,T+1,len(B),T+1))
    for j in range(0,len(mass),384):
        H=slice(j,j+384);p=mass[H].astype(float)
        for sign in [1,-1]:
            z=(u if sign>0 else v)[H];q=(c if sign>0 else -v)[H]
            A=series(z,v[H],q,S+1,True)
            D=series(z,v[H],q,T+1,False)
            K+=A[:,:S,:S].reshape(len(p),-1).T@(D[:,:T,:T].reshape(len(p),-1)*p[:,None])
            if sign<0: continue
            U,V,C,W=u[H,None],v[H,None],c[H,None],w[H,None]
            P=powers(U[:,0],S+2)
            ps=W-P[:,2:]-(np.arange(S+1)+1)*V*P[:,2:]-(np.arange(S+1)+2)*C*P[:,1:-1]
            a=np.stack([A[:,:,i-2:k-2].sum(2) for i,k in zip(B[:-1],B[1:])]+[ps-A[:,:,:S].sum(-1)],2)
            af=a.copy();af[:,:,0]+=W-ps
            D[:,:,T]=1/W-D[:,:,:T].sum(2)
            right=D.reshape(len(p),-1)*p[:,None]
            for x,full in [(a,False),(af,True)]:
                block=(x.astype(float).reshape(len(p),-1).T@right)
                block=block.reshape(S+1,len(B),T+1,T+1).transpose(0,2,1,3)
                if full:
                    R[S]+=block[S];R[:S,T]+=block[:S,T]
                else:R[:S,:T]+=block[:S,:T]
    K=K.reshape(S,S,T,T).transpose(0,2,1,3).reshape(S*T,S*T)
    K=K*rt.ravel()[:,None]/rt.ravel()
    K=(K+K.T)*.5
    assert np.isfinite(K).all() and np.sum(abs(K),1).max()<2.6
    E=mass@powers(2*v/(1+v),S+2)
    assert E[S+2]<.008633 and E[T+2]<.039044
    # V^h and V^h(1-V) of the substitute.
    p=v.astype(float); y=np.ones(len(p)); m=mass.astype(float)
    dat=np.zeros((3202,2))
    for i in range(len(dat)):
        dat[i]=m@y,m@(y*(1-p)); y*=p
    dat+=2e-11
    h=np.arange(98,1594)[:,None];j=h+t
    U=np.minimum(dat[j,0],.41*(h-1)*dat[j,1])
    cs=(np.sum(U**2/(h*(h-1)))+T*.41**2*dat[1594,1]*dat[1594,0])/.095
    h=np.arange(2,1594)[:,None];v=np.arange(26,1593)
    j=h+v;U=np.minimum(.41*(h-1)*dat[j,1],dat[j,0]*(h-1)/(2.718*(v+1)))
    ct=2*np.sum(U/(h*(h-1))*hi[v+1]**2)
    ct+=2*.41*dat[1594,0]*(.41/1594+2*hi[1593])
    print("minus charges",cs,ct)
    assert cs<1.98e-6 and ct<3.55e-6
    return K,R
def proxy(K,R,eta,b,mcap,power=.25,debug=False):
    assert .74<eta<.89 and .36<b<.40 and .24<=mcap<=.42
    def fee(n,u):
        def H(m):return ((2/3-b)*m+(1/3-b)*n)/(eta*(m+n)**2)
        return np.minimum(H(n),H(u))
    fs=fee(hi[S+2+t],np.minimum(mcap,hi[t+1]))
    ft=fee(hi[B+T],hi[T+1])
    V=np.zeros((len(B),T+1))
    te=np.array([1.,.5054,.2884,.1873,.1319,.0983,.0763,.0612,.0503,.0423,.0361]+[.035]*(T-11))
    vp=np.minimum(1.,(B/6.)**(-power))*np.array([1.,1.16,1.16,1.1,1.06,1.04,1.,1.])
    V[:-1,:T]=vp[:-1,None]*te
    for j in range(200):
        row=(R[S,:T].reshape(T,-1)@V.ravel())/(fs-.125)
        col=(R[B-2,T].reshape(len(B),-1)@V.ravel())/(ft-.12)
        V[-1,:T]=row; V[:,T]=col
        V=np.maximum.accumulate(np.maximum.accumulate(V[::-1,::-1],axis=0),axis=1)[::-1,::-1]
    assert V.max()<2 and V.min()>.002
    assert np.all(V[:-1]>=V[1:]) and np.all(V[:,:-1]>=V[:,1:])
    w=V.copy();w[:-1,:T]=0.
    cut=R[:S,:T].reshape(S,T,-1)@w.ravel()/V[B0,:T]
    rows=(R[S,:T].reshape(T,-1)@V.ravel())/V[-1,:T]
    cols=(R[B-2,T].reshape(len(B),-1)@V.ravel())/V[:,T]
    if debug:print("cut",cut[[0,1,10,40,-1],0],"G",np.min(fs-rows),np.min(ft-cols),"V",V.min(),V.max())
    assert np.min(fs-rows)>.12 and np.min(ft-cols)>.11
    assert np.min(cut)>0 and np.max(cut)<1
    Q=K+np.diag(cut.ravel()+.00042)
    assert np.sum(abs(Q),axis=1).max()<4
    return Q,eta*8.1e-6
if __name__=="__main__":
    K,R=matrix()
    for a,b in [(.136694074,.367923828),(.128035175,.379960179)]:
        for m in [.32,.4]:
            proxy(K,R,6.40018*a,b,m,debug=True)
    print("passed")