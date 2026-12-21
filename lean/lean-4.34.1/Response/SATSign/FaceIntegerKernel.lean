module

public import Response.SATSign.GridCore
@[expose] public section

/-! The executable verifier shares these literal integer definitions with
the formal proof, without loading any analytic proof dependencies. -/
namespace Response.SATSign

def floorSqrtInt (x : Int) : Int := (Nat.sqrt x.toNat : Int)

def radicalGrid (d e n Q : Int) (C : Box) : Box :=
  let l := (C.lo + floorSqrtInt (C.lo^2-e)) / d
  let u := ceilDiv (C.hi + floorSqrtInt (C.hi^2-e)+1) d
  ⟨(l*l-n*n)/Q,ceilDiv (u*u-n*n) Q⟩

def replyIntercept (E b n p v Q : Int) : Box :=
  ⟨(E-b)*n+(p*v)/Q,(E-b)*n+ceilDiv (p*v) Q⟩

def faceRadical (E b n p v q Q : Int) : Box :=
  radicalGrid (2*E-3*b) (b*(2*E-3*b)*n^2) n Q (replyIntercept E b n p v q)

def faceShrinkLo (E b n p v q Q old cap : Int) : Int :=
  if 0<v then max old (min cap (faceRadical E b n p v q Q).lo) else old

def faceShrinkHi (E b n p v q Q old : Int) : Int :=
  if 0<v then min old (faceRadical E b n p v q Q).hi else 0

def gridLossFloor (E b n W m : Int) : Int :=
  ((2*E-3*b)*m+(E-3*b)*n)*(m-n)^2/(3*W)

def gridSlopeFloor (E b n W m : Int) : Int :=
  (m-n)*((2*E-3*b)*m-b*n)*(E^2/2)/(m*W)

def gridCenterRoot (n p Q : Int) : Int := floorSqrtInt (n^2+p*Q)

def faceAbs (x : Int) : Int := max x (-x)

def gridScoreCell (E Z P Q b η n W p r a d : Int) : Int :=
  let m := gridCenterRoot n p Q
  let G := 2*η*a*(E^4/(E*Z*P))
  let g := max (faceAbs (G-gridSlopeFloor E b n W m)) (faceAbs (G-gridSlopeFloor E b n W (m+1)-1))
  η*(a*p+d*r)*(E^4/(E*Z*P^2))-gridLossFloor E b n W m+ceilDiv (g*r) P

def schurFeeAt (E b η n m D : Int) : Int :=
  (D*E*((2*E-3*b)*m+(E-3*b)*n))/(3*η*(m+n)^2)

def gridNullFee (E b η n u Q D : Int) : Int :=
  let m := gridCenterRoot n u Q+1
  min (schurFeeAt E b η n n D) (schurFeeAt E b η n m D)

end Response.SATSign
