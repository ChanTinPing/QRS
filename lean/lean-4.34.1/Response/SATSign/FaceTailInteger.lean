module

public import Response.SATSign.GridCore
@[expose] public section

namespace Response.SATSign

def tailGridScalar : Int := 2^40
def tailGridScale : Int := 2^64
def tailGridMass : Int := 10^22

structure TailPowerTable where
  v : Array Int
  e : Array Int
  k : Array Int
  torS : Int
  torT : Int
  deriving Repr

/-- The independent two-arm table. The three usages of the ratio have
different directions: V downward for the complement and C comparison,
one extra unit upward for the positive moment powers. -/
def gridTailPowers (arms : Array (Int × Int)) : TailPowerTable := Id.run do
  let L := tailGridScale
  let E := tailGridScalar
  let A := tailGridMass
  let mut vs : Array Int := Array.replicate 3202 0
  let mut es : Array Int := Array.replicate 3202 0
  let mut cs : Array Int := Array.replicate 26 0
  let mut torS := 0
  let mut torT := 0
  for (a,p) in arms do
    for (b,q) in arms do
      let w := A*(a+b)-a*b
      let d0 := (A-b)*a*L/w
      let mut c0 := a*b*L/w
      let d := d0+1
      let pq := p*q
      for j in [0:26] do
        cs := cs.set! j (cs[j]!+pq*c0)
        c0 := c0*d0/L
      let mut u := L
      for j in [0:3202] do
        vs := vs.set! j (vs[j]!+pq*u)
        es := es.set! j (es[j]!+pq*u*(L-d0))
        u := ceilDiv (u*d) L
      let g := ceilDiv (2*L*d) (L+d)
      torS := torS+pq*ceilDiv (g^98) (L^97)
      torT := torT+pq*ceilDiv (g^28) (L^27)
  return ⟨vs.map (ceilDiv · (A*A)), es.map (ceilDiv · (L*A*A)),
    cs.map (fun x=>x*E/(L*A*A)-ceilDiv (28*E) (10^6)), torS,torT⟩

structure TailFiniteLedger where
  first : Int
  second : Int
  hasTests : Bool
  deriving Repr

def gridTailCharges (arms : Array (Int × Int)) (hi : Array Int) : TailFiniteLedger := Id.run do
  let L := tailGridScale
  let E := tailGridScalar
  let A := tailGridMass
  let u := gridTailPowers arms
  let H2 := hi.map (fun j=>ceilDiv (j*j*L) (E^2))
  let mut normS := 0
  for s in [98:1594] do
    for j in [s:s+26] do
      let b := min u.v[j]! (ceilDiv (41*((s:Int)-1)*u.e[j]!) 100)
      normS := normS+ceilDiv (b*b) ((s:Int)*((s:Int)-1))
  let pS := normS*10000+26*41^2*u.e[1594]!*u.v[1594]!
  let qS := 950*L*L
  let mut normT := 0
  for t in [26:1593] do
    let w := H2[t+1]!
    for s in [2:1594] do
      let j := s+t
      normT := normT+ceilDiv (w*min (ceilDiv (41*u.e[j]!) 100)
        (ceilDiv (1000*u.v[j]!) (2718*((t:Int)+1)))) (s:Int)
  let pT := 2*normT*(100*159400*E)+82*u.v[1594]!*L*(41*E+2*hi[1593]!*159400)
  let qT := L*L*100*159400*E
  let valid := u.torS*10^6<8633*L*A*A && u.torT*10^6<39044*L*A*A &&
    u.k.all (0<·) && pS *10^8<198*qS && pT*10^8<355*qT
  return ⟨ceilDiv (pS*10^12) qS,ceilDiv (pT*10^12) qT,valid⟩

end Response.SATSign
