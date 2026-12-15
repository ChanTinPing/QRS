"""3-SAT XXVIII.  Python 3, NumPy (binary64 BLAS), python-flint 0.9.0.
Use on x86-64 with extended precision np.longdouble and assertions enabled.
Run verify_null_arm.py separately for the arm substitution.
"""
import numpy as np
from verify_null_arm import armraw,inputs,R
LD=np.longdouble
S,T=96,26
s=np.arange(2,S+2);t=np.arange(T);nn=s[:,None]+t
rt=np.sqrt(1/(s*(s-1)))[:,None]+0*t
def law():
 x=np.array([[LD(str(i)),LD(str(j))] for i,j in armraw],dtype=LD)/LD("10000000000000000000000")
 a,w=x.T
 a,b=(np.broadcast_to(T,(len(a),len(a))).ravel() for T in (a[:,None],a))
 mass=(w[:,None]*w).ravel()
 W=a+b-a*b
 return (1-a)*b/W,(1-b)*a/W,a*b/W,a/W,b/W,mass
def series(u,v,c,N,inner):
 L=N+2 if inner else N
 y=np.zeros((L,L,len(u)),dtype=LD)
 if inner:
  y[0,0]=1; y[0,1]=-v
 else:
  y[0,0]=1
  for j in range(1,N):y[0,j]=y[0,j-1]*v
 for n in range(1,L):
  y[n]=y[n-1]*u
  y[n,1:]+=y[n-1,:-1]*c
  for j in range(1,L):
   y[n,j]+=y[n,j-1]*v
 return ((y[2:,2:] if inner else y).astype(float).transpose(2,0,1))
def powers(u,n):
 z=np.ones((len(u),n+1),dtype=LD)
 for j in range(1,n+1): z[:,j]=z[:,j-1]*u
 return z
def matrix(debug=True):
 u,v,c,ic,w,mass=law()
 te=np.array([1.,.5054,.2884,.1873,.1319,.0983,.0763,.0612,.0503,.0423,.0361]+[.035]*(T-11))
 assert np.min(w)>7e-11 and mass@(1/w)<4.3
 K=np.zeros((S*S,T*T))
 cut=np.zeros((S,T)); bound=np.zeros(T)
 for j in range(0,len(mass),384):
  H=slice(j,j+384);p=mass[H].astype(float)
  for sign in [1,-1]:
   z=(u if sign>0 else v)[H];q=(c if sign>0 else -v)[H]
   A=series(z,v[H],q,S,True)
   B=series(z,v[H],q,T,False)
   K+=A.reshape(len(p),-1).T@(B.reshape(len(p),-1)*p[:,None])
   if sign<0: continue
   U,V,C,W=u[H,None],v[H,None],c[H,None],w[H,None]
   P=powers(U[:,0],S+1)
   ps=W-P[:,2:]-(s-1)*V*P[:,2:]-s*C*P[:,1:-1]
   ph=ps-A.sum(-1)
   qh=(1/W-B.sum(-1))*te[-1];qs=B@te+qh
   bound+=np.sum(p[:,None]*W*qs,axis=0)/te
   cut+= (ph.T@(p[:,None]*qs)+A.sum(-1).T@(p[:,None]*qh))/te
 E=mass@powers(2*v/(1+v),S+2)
 skewS=E[S+2]; skewT=E[T+2]
 K=K.reshape(S,S,T,T).transpose(0,2,1,3).reshape(S*T,S*T)
 K=K*rt.ravel()[:,None]/rt.ravel()
 if debug: print('cut',np.round(cut[[0,1,2,4,6,12,18,27,36,-1],0],7),'bound',np.round(bound,5),'eps',skewS,skewT, 'asym', np.max(abs(K-K.T)),flush=True)
 assert skewS<.008633 and skewT<.039044
 K=(K+K.T)*.5
 assert np.isfinite(K).all() and cut.min()>0 and cut.max()<1 and np.sum(abs(K),axis=1).max()<2.6
 return K,cut,bound,skewS,skewT

N0=inputs()
hi=np.array([float(e.upper()) for e in N0])+2e-14
lo=np.array([float(e.lower()) for e in N0])-2e-14
mu=np.broadcast_to(hi[t+1],(S,T)).reshape(-1,1)
low,high,wt=[q.reshape(-1,1) for q in [lo[nn],hi[nn],rt]]
def verify(k,aa,bb,grid,niter):
 r=-R(k)/10
 f=(r.exp()-1)/r; g=(f-1)/r
 fp=(r.exp()-f)/r; gp=(fp-g)/r
 assert gp/fp<R(bb)/10**9 and g-f*gp/fp<R(aa)/10**9
 a=aa/10**9;b=bb/10**9;eta=6.40018*a
 budget=.00205
 # high blocks (rectangular complement)
 def charge(n,m):return ((1/3-b)*n+(2/3-b)*m)/((m+n)**2*eta)
 ns=hi[t+S+2]
 assert np.min(np.minimum(charge(ns,ns),charge(ns,np.minimum(.383,hi[t+1])))-bound)>.18
 nt=hi[T+2]
 assert min(charge(nt,nt),charge(nt,hi[T+1]))-bound[-1]>1.7
 A=2/3-b
 Q=K+np.diag(cut.ravel()+budget);Qa=abs(Q)
 grid=np.array(grid)/1000; ml,mh=grid[:-1],grid[1:]
 L=ml*ml-high[0]*high[0]-1e-12
 U=np.minimum(mu,mh)
 U[T:]=np.minimum(U[T:],mh-(lo[1]-mh)**2/(1-lo[1]))

 U=U*U-low*low+1e-12
 assert 0<U.min() and U.max()<.16
 Y=U.copy();X=np.zeros_like(Y)
 X[0]=L
 def solve(Kz):
  c=((1-b)*high+2*eta*np.maximum(Kz,0.)/wt)
  m=(c+np.sqrt((c*c-3*A*b*high**2).clip(min=0)))/(3*A)
  return ((m+high)*(m-high)).clip(min=0)
 for ii in range(niter):
  cn=Q@((X+Y)*(.5*wt))
  rd=Qa@((Y-X)*(.5*wt))
  x=solve(cn-rd-1e-10);y=solve(cn+rd+1e-10)
  x[0]=0;y[0]=1
  X=np.maximum(X,np.minimum(U,x-1e-10))
  Y=np.minimum(Y,y+1e-10)
 C=(X+Y)*.5;rad=(Y-X)*.5
 assert np.min(rad)>=0 and np.max(Y)<.16 and np.min(X)>=0
 mc=np.sqrt(high**2+C)
 def D(m):return (A*(m+.5*mc)-b*high*high/(2*mc))/(m+mc)**2/eta
 Dx=np.minimum(D(np.sqrt(high**2+Y)),D(np.sqrt(high**2+X)))
 H=Q@(C*wt)
 G=(2*eta*H-wt*(mc-high)*(3*A*mc-b*high)/(2*mc))
 base=(eta*H*C*wt-wt**2*(mc-high)**2*(A*mc+(A-1/3)*high)).sum(0)
 err1=(abs(G)*rad*wt).sum(0)
 err2=(np.maximum(Qa@(rad*wt)-Dx*(rad*wt),0)*rad*wt).sum(0)*eta
 err3=eta*(1.52e-5)**2*2/.0003
 sc=base+err1+err2+err3

 print('tangent',k,'bins',len(sc),'scaled bounds',sc*10**6)
 assert np.max(sc)<-1e-6

if __name__=='__main__':
 assert np.finfo(LD).eps<=2.**-63 and np.finfo(float).eps==2.**-52
 assert low.min()>.002 and high.max()<.27 and wt.min()>.01
 K,cut,bound,es,et=matrix()
 verify(6,136694074,367923828,list(range(315,376,5)),75)
 verify(8,128035175,379960179,[375,377,379,381,382,383],125)
 print('passed')
