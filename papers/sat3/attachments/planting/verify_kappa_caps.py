"""Dual caps for posterior moments. x86-64; see KAPPA-CAPS.md."""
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
 assert 0<=a<=10 and 0<b<=15 and s in [2,5,10,20,40,80]
 assert max(k for k,v in poly)<=1593 and sum(abs(v) for k,v in poly)<600*10**12
 assert len(w)<100
 P,Tp=bez(M,4)
 X,Tx=bez(N,2)
 anchor=np.sqrt(1-Tp*p)
 A=((1-anchor)**2/2)+(p*(P-Tp)/2)*(1/anchor-1)
 r=1-Tx*x
 B=w*(1+x*(X-Tx)/(2*r))/np.sqrt(r)
 assert B.min()>0
 f=expint(P,s)+a*P*P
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
  Q=f.T.astype(float)-float(2*b)*(B[z].astype(float)@A.T.astype(float))-D[z].astype(float)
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
 M0=R(t)/1000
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
if __name__=="__main__":
    assert np.finfo(ld).eps<=2.**-63 and np.finfo(float).eps==2.**-52
    check_V()
    trials=loads(Path(__file__).with_name("kappa_caps.json").read_text())
    target=[(2,0,411),(5,0,361),(10,383,324),(20,383,299),
            (10,393,320),(20,393,287),(40,393,270),(80,393,262),
            (10,403,310),(20,403,262),(40,403,232),(80,403,218)]
    assert len(trials)==len(target)
    for data,(s,t,cap) in zip(trials,target):
        assert data[:3]==[s,t,740]
        assert bivar(data)+1.e-6<cap/1000
    print('all dual caps passed')
