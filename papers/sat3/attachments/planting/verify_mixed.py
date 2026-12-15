"""3-SAT XXX, high kappa through .393. See MIXED-CAPS.md.
Requires South verify_null_arm, verify_middle, North verify_fine in PYTHONPATH.
"""
from verify_middle import hi,lo,rt,low,high,wt,mu,T
from verify_fine import matrix,proxy
from verify_null_arm import inputs,R
import numpy as np
from pathlib import Path
from json import loads
ld=np.longdouble
def expint(x,j):
 p=ld(1)
 while j:
  if j%2:p=p*x
  x=x*x;j//=2
 return p
def endpoints(n,degree):
 a=np.arange(n+1,dtype=ld)/n
 u=1-expint(1-a,degree)
 return np.column_stack((u[:-1],u[1:])).reshape(-1,1)
def bez(n,d):
 u=endpoints(n,d)
 return u,np.repeat((u[::2]+u[1::2])/2,2,axis=0)
def bivar(data,N=2048,M=512):
 s,t,h,i,j,trial,poly=data
 x,p,w=(np.array(trial,dtype=ld)/np.array([10**14,10**14,10**12],dtype=ld)).T
 a,b=ld(i)/10**10,ld(j)/10**10
 assert all(0<=x0<99990000000000 and 0<=p0<=10**14 and q0>0 for x0,p0,q0 in trial)
 assert w.min()>0 and w.sum()<1.01 and x.min()>=0 and x.max()<.9999 and p.min()>=0 and p.max()<=1
 assert -1<=a<=0 and 0<b<=15 and s in [2,3,4,5] and t in [0,1,2]
 assert max(k for k,v in poly)<=1593 and sum(abs(v) for k,v in poly)<600*10**12
 assert len(w)<100 and all(p==10**14 or p<=99990000000000 for _,p,_ in trial)
 P,Tp=bez(M,4)
 X,Tx=bez(N,2)
 anchor=np.sqrt(1-Tp*p)
 A=((1-anchor)**2/2)+(p*(P-Tp)/2)*(1/anchor-1)
 r=1-Tx*x
 B=w*(1+x*(X-Tx)/(2*r))/np.sqrt(r)
 assert B.min()>0
 f=expint(P,s)
 if t==0: Xp=ld(1)+0*X
 else:Xp=expint(X,t)
 a2=a*Tp*(2*P-Tp)
 D=0
 for k,v in poly:
  if k==0:g=ld(1)
  elif v>0:g=(Tx+k*(X-Tx))*expint(Tx,k-1)
  else:g=expint(X,k)
  D+=ld(v)/10**12*g
 # F-L <= R; look for a common slope across each strip in X
 peak=-1
 for u in range(0,len(X),200):
  z=slice(u,u+200)
  Q=Xp[z].astype(float)*f.T.astype(float)+a2.T.astype(float)-float(2*b)*(B[z].astype(float)@A.T.astype(float))-D[z].astype(float)
  H=(P.T-X[z]).astype(float)
  # candidate slope by bisection on minimizing max residual
  low=np.full((len(Q)//2,1),-100.);up=-low
  for k in range(22):
   mid=(low+up)/2
   L=Q-H*np.repeat(mid,2,axis=0)
   im=np.argmax(L.reshape(len(mid),-1),axis=1)
   sd=H.reshape(len(mid),-1)[np.arange(len(mid)),im].reshape(-1,1)
   low=np.where(sd>0,mid,low);up=np.where(sd>0,up,mid)
  BETA=np.repeat((low+up)/2,2,axis=0)
  assert np.max(abs(BETA))<=100 and np.isfinite(Q).all()
  peak=max(peak,np.max(Q-H*BETA))
 # Energy of proxy; explicit sparse sums
 h0=(w[:,None]*w*((1-np.sqrt(1-p[:,None]*p))**2/2)/np.sqrt(1-x[:,None]*x)).sum()
 pr=sum(R(v)*bounds[k] for k,v in poly)/10**12
 M0=R(393)/1000
 cost=pr+R(j)/10**10*(R("0.127281")+R(str(h0))+R("1e-12")-R(h)/1280036*100)-R(i)/10**10*M0
 print(s,t,"cost",float(cost.upper()),"pad",round(float(peak),8),"total",float(cost.upper())+float(peak),flush=True)
 return float(cost.upper())+float(peak)
bounds=inputs()

def check_V():
    b=R(1);V=R(0)
    for i,z in enumerate(bounds[1:]):
        V+=b*z*z/2
        b*=R(2*i+1)/(2*i+2)
    V+=b*bounds[-1]*(4-sum(bounds[1:]))/2
    print("V",V)
    assert V<R("0.127281")

targets=[[3,0,3801],[2,1,2571],[3,1,2488],[4,1,2423],[5,1,2375],[2,2,1874],[3,2,1839]]
def verify(k,aa,bb,grid,niter):
 r=-R(k)/10
 f=(r.exp()-1)/r; g=(f-1)/r
 fp=(r.exp()-f)/r; gp=(fp-g)/r
 assert gp/fp<R(bb)/10**9 and g-f*gp/fp<R(aa)/10**9
 a=aa/10**9;b=bb/10**9;eta=6.40018*a
 A=2/3-b
 Q,err3=proxy(K,Rdat,eta,b,.299,debug=True);Qa=abs(Q)
 grid=np.array(grid)/1000; ml,mh=grid[:-1],grid[1:]
 L=ml*ml-high[0]*high[0]-1e-12
 U=np.minimum(mu,mh)
 for j,v in [(5,.361),(10,.324),(20,.299)]:
  U[(j-2)*T:]=np.minimum(U[(j-2)*T:],v)
 for j,e,val in targets:
  H=slice((j-2)*T+e,None,T)
  U[H]=np.minimum(U[H],val/10000.)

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

 sc=base+err1+err2+err3

 print('tangent',k,'bins',len(sc),'scaled bounds',sc*10**6)
 assert np.max(sc)<-1e-6

if __name__=="__main__":
    assert np.finfo(ld).eps<=2.**-63 and np.finfo(float).eps==2.**-52
    check_V()
    trials=loads(Path(__file__).with_name("mixed_caps.json").read_text())
    assert len(trials)==len(targets)
    for data,(s,t,cap) in zip(trials,targets):
        assert data[:3]==[s,t,740]
        assert bivar(data)+1.e-6<cap/10000.
    assert low.min()>.002 and high.max()<.27 and wt.min()>.01
    K,Rdat=matrix()
    verify(7,132289363,373913589,[383,385,387,389,391,392,393],90)
    print("all mixed caps and stationary boxes passed")
