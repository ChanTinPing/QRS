"""Reproduce a nonuniform interpolation proof without changing any tagged cut.
Uses only the Python standard library and tagged2.json. Every accepted interval
is rechecked from its endpoints. Proposal arithmetic is never trusted.
"""
from functools import cache
from pathlib import Path
import json
from bisect import bisect_left

assert __debug__
S=10**12
D=640017
N=1024
NN=N*N
data=json.loads(Path(__file__).with_name('tagged2.json').read_text())
K=data['K']
tol=[55000000,31000000,31000000,31000000,39000000,31000000,42000000,47000000,70000000]
def ceil(a,b):return -(-a//b)
def horner(lst,nu):
 r=0
 for v in reversed(lst):r=r*nu//NN+v
 return r
def dy(a,b,c):return D*(a+b-c)//100000
def proposal(vals,i):
 # Lower hull in (k^2,vals[k]); highest slope supporting its value at i^2.
 l=[]
 for k,w in enumerate(vals):
  while len(l)>=2:
   a,b=l[-2:]
   if (w-vals[b])*(b*b-a*a)>(vals[b]-vals[a])*(k*k-b*b):break
   l.pop()
  l.append(k)
 j=bisect_left(l,i)
 a,b=l[j-1],l[j]
 return (vals[a]-vals[b])*NN//(b*b-a*a)
def receipt(ref,slack):
 P,beta,A,B,C=ref
 assert len(P)==34 and len(K)==25 and len(A)==len(B)==len(C)==170
 assert all(a>=c>=0 and b>=0 for a,b,c in zip(A,B,C)) and min(K)>=0
 assert sum(P)>=S
 slope=sum(k*max(z,0) for k,z in enumerate(P))
 start=max(1,N*S//max(slope,S))
 assert slope*start<=N*S
 for i in range(start+1,N//9):
  lim=sum(k*(v if v>0 else (v*(NN-i*i)**(k-1)//NN**(k-1)+1)) for k,v in enumerate(P) if k)
  if lim*i>N*S:break
  start=i
 assert 0<start<N
 L=dy(sum(A),ceil(sum(K)*sum(B),S),0)+1
 maxB=ceil(sum(ceil(b,i) for i,b in enumerate(B,2))*D,100000)
 def curvature(z):
  return (-horner([-max(0,v)*k*(k-1) for k,v in enumerate(P) if k>=2],z)) + ceil(-horner([-v*k*(k-1) for k,v in enumerate(K,1) if k>=2],z)*maxB,S)
 @cache
 def col(k):
  y=k*k;t=NN-y
  return y*horner([0]+A,t)//NN,y*horner([0]+B,t)//NN,ceil(y*(-horner([0]+[-c for c in C],t)),NN)
 @cache
 def keys(i):
  z=NN-i*i
  return horner(P,z)+i*S//N,horner([0]+K,z),ceil(z*z*S,NN*NN),curvature(z)
 def floor(i,k):
  a,v,w,_=keys(i)
  s,t,u=col(k)
  return a-ceil(k*S,i)+dy(s,t*v//S,ceil(u*w,S))
 @cache
 def row(i):
  vals=[floor(i,k) for k in range(N+1)]
  h=proposal(vals,i)
  e=min(v+h*k*k//NN for k,v in enumerate(vals))-ceil(h*i*i,NN)-ceil(max(0,2*h)+10*L,8*NN)
  return h,e
 # Only choose the knots. The verifier below does not rely on this traversal.
 def knots(i,j):
  dt=j*j-i*i
  a,b=row(i);c,d=row(j)
  if min(b,d)+slack>=ceil(max(0,a-c)*dt,4*NN)+ceil(keys(i)[3]*dt*dt,8*NN*NN):
   return [i]
  assert j-i>=2,(i,j,b,d)
  m=(i+j)//2
  return knots(i,m)+knots(m,j)
 xs=knots(start,N)+[N]
 slopes=[row(i)[0] for i in xs]
 return verify(P,A,B,C,maxB,xs,slopes,start,slack,keys,floor,L,col)
def verify(P,A,B,C,maxB,xs,slopes,start,slack,keys,floor,L,col):
 assert xs[0]==start and xs[-1]==N and len(xs)==len(slopes)
 budget=[slack]*len(xs)
 for t,(i,j) in enumerate(zip(xs,xs[1:])):
  assert i<j
  dt=j*j-i*i
  b=slack-ceil(max(0,slopes[t]-slopes[t+1])*dt,4*NN)-ceil(keys(i)[3]*dt*dt,8*NN*NN)
  budget[t]=min(budget[t],b)
  budget[t+1]=min(budget[t+1],b)
 # Numeric lane proof for the same knots. The signed O(1) price is
 # moved to either side before packing, according to its exact sign.
 Q=100000
 digits=144
 threshold=1<<digits; base=2*threshold
 def pack(values):
  z=0
  for t in values:
   assert 0<=t<threshold
   z=z*base+t
  return z
 rows=[(1,k,k*k,*col(k)) for k in range(N+1)]
 products=[pack(s) for s in zip(*rows)]
 limits=[max(s) for s in zip(*rows)]
 M=threshold*products[0]
 top=0
 print('count',len(xs),'negative slopes',sum(q<0 for q in slopes));land=[]
 for i,h,b in zip(xs,slopes,budget):
  _,ph,xx,junk=keys(i)
  U=[max(0,v) for v in P];V=[max(0,-v) for v in P]
  a=horner(U,NN-i*i)+horner([-v for v in V],NN-i*i)+i*S//N
  alpha=Q*i*S*((a+b-ceil(max(0,2*h)+10*L,8*NN))*NN-h*i*i)
  coefs=[alpha,-Q*S*S*NN,Q*i*S*h,D*i*NN*S,D*i*NN*ph,-D*i*NN*xx]
  Dbound=sum(abs(x)*limit for x,limit in zip(coefs,limits))
  assert Dbound<threshold
  top=max(top,Dbound.bit_length())
  z=M+sum(x*val for x,val in zip(coefs,products))
  assert (z&M)==M
  assert alpha>=0 and h>=0
  assert max(sum(A),sum(B),sum(C))<=10**13
  assert sum([abs(c)*v for c,v in zip(coefs,[1,N,NN]+[10**13]*3)])<threshold
  land.append((i,h,alpha//(Q*i*S),ph,xx,max(0,b),max(0,-b),ceil(2*h+10*L,8*NN)))

 assert S+sum(V)<=sum(U)
 assert start*sum(k*v for k,v in enumerate(U))<=N*S+start*horner([k*v for k,v in enumerate(V) if k],NN-start*start)
 return land,products,U,V,L,maxB,top

def generate(which):
 P,beta,A,B,C=data["tests"][which]
 ref=[P,beta,A,B,C]
 xs,products,U,V,L,maxB,top=receipt(ref,tol[which])
 print(which,len(xs),L,maxB,top,flush=True)
 ns="Response.SATSign.Tagged.Packing.Profile"+str(which)
 txt=f"""import SATTaggedKnot
namespace {ns}
set_option maxHeartbeats 100000000
set_option maxRecDepth 40000
def cols : Row := ⟨""" + ', '.join(map(hex,products))+"⟩\n"
 for key,arr in zip('UVKABC',(U,V,K,A,B,C)):txt+=f"def {key} : List Nat := {arr}\n"
 txt+=f"def cost : Nat := {L}\ndef maxB : Nat := {maxB}\ndef price : Nat := {tol[which]}\ndef beta : Nat := {beta}\n"
 txt+='def knots : List Knot := ['
 txt+=',\n  '.join("⟨"+', '.join(map(str,x))+"⟩" for x in xs)+"]\n"
 txt+=f"""
theorem knot_checks : knots.all (fun x => x.test 1024 1000000000000 100000 640017 144 10000000000000 cost cols U V K) = true := by
  decide +kernel

#print axioms knot_checks
end {ns}
"""
 p=Path(f'SATTaggedProfile{which}.lean')
 p.write_text(txt)
 out=f"""import SATTaggedProfile{which}
namespace {ns}
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
"""
 for name,exp in zip(('one','lin','quad','left','middle','right'),('(fun _ => 1)','id','(fun k => k*k)','(col false 1024 A)','(col false 1024 B)','(col true 1024 C)')):
  out+=f"""theorem packed_{name} : cols.{name} = pack 144 {exp} 1025 := by
  decide +kernel
#print axioms packed_{name}
"""
 out+=f"""
theorem assembled_cols : cols = assembled A B C 1024 144 :=
  congrArg₆ Row.mk packed_one packed_lin packed_quad packed_left packed_middle packed_right

#print axioms assembled_cols
end {ns}
"""
 out=out.replace('  congrArg₆ Row.mk packed_one packed_lin packed_quad packed_left packed_middle packed_right','  by\n    unfold assembled arrays\n    rw [← packed_one,← packed_lin,← packed_quad,← packed_left,← packed_middle,← packed_right]')
 Path(f'SATTaggedColumns{which}.lean').write_text(out)
if __name__=='__main__':
 import sys
 for which in (map(int,sys.argv[1:]) if len(sys.argv)>1 else range(9)):
  generate(which)
