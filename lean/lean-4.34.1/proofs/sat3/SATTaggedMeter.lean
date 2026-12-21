module

public import SATTaggedAux
public import SATTaggedFixed
@[expose] public section

/-! Only the first three prices and the combined intercept depend on a
cell. Check those rational calculations exactly, then transfer to ℝ. -/
namespace Response.SATSign.Tagged.Packing
local notation "S" => 1000000000000

def qx (x : ℕ) : ℚ := (x:ℚ)/((1000000000000:ℕ):ℚ)

def Aux.meter (B : Aux) (o : Offer) : Bool :=
  let l := qx o.a
  let h := qx o.A
  let t := qx o.t
  let E := qx B.e.h
  let e := qx B.f.h
  let a := 1-E
  let b := 1-2*E+qx B.g.l
  let A := 1-qx B.f.l
  let c := 1-2*qx B.f.l+qx B.h.h
  let z := qx B.z.l
  let v := qx o.A + qx o.a - (qx o.T+qx o.t)/2
  let m := qx B.m
  let M := qx B.M
  let s := (E-e)/(h-l)
  let r := (M-m)/(h-l)
  let H : ℚ := 1416008/10000000
  let ξ := H*((1+b)*s+a*(2*s-2*z))+r
  let η := H*a*z
  let I := H*a*(2-2*E+z*(1+v-2*l+t))+m-4291995953/10000000000-ξ*l-η*t
  let p := qx 59891597155
  let q := qx 2116784212
  let d := (1-c)*qx 2361659817
  let K : ℚ := 4000/141
  let J := H*p^2 + 2*p*((1-p)*q) + K*((1-p)*q)^2 +
    b*(H*p+(1-p)*q)/2 + p*d/2 + (500/47)*d^2
  let X := 2*H*p+2*(1-2*p)*q-2*K*(1-p)*q^2+b*(H-q)/2+d/2
  let Y := (2*p+2*K*(1-p)*q+b/2)*(1-p)
  let Z := p/2+(1000/47)*d
  decide (0 ≤ a ∧ 0 ≤ b ∧ A ≤ 1 ∧ c ≤ 1 ∧
    m^2 ≤ ((4291990799:ℚ)/10000000000)^2-l/(640017/100000) ∧
    M^2 ≤ ((4291990799:ℚ)/10000000000)^2-h/(640017/100000) ∧
    (o.ξ:ℚ) ≤ S*ξ ∧ (o.η:ℚ) ≤ S*η ∧
    (o.p:ℚ) ≤ S*X ∧ (o.q₁:ℚ) ≤ S*((1-A)*(1+b)) ∧
    (o.q₂:ℚ) ≤ S*((1-c)*a+(1-c)*Z) ∧ (o.q₃:ℚ) ≤ S*Y ∧
    (o.z:ℚ)-(cFixed:ℚ) ≤ S*(I+J-X*p-Y*q-Z*d))

def Aux.real (B : Aux) (o : Offer) : Prop :=
  let l := ux o.a
  let h := ux o.A
  let t := ux o.t
  let E := ux B.e.h
  let e := ux B.f.h
  let a := 1-E
  let b := 1-2*E+ux B.g.l
  let A := 1-ux B.f.l
  let c := 1-2*ux B.f.l+ux B.h.h
  let z := ux B.z.l
  let v := ux o.A + ux o.a - (ux o.T+ux o.t)/2
  let m := ux B.m
  let M := ux B.M
  let s := (E-e)/(h-l)
  let r := (M-m)/(h-l)
  let H : ℝ := 1416008/10000000
  let ξ := H*((1+b)*s+a*(2*s-2*z))+r
  let η := H*a*z
  let I := H*a*(2-2*E+z*(1+v-2*l+t))+m-4291995953/10000000000-ξ*l-η*t
  let p := ux 59891597155
  let q := ux 2116784212
  let d := (1-c)*ux 2361659817
  let K : ℝ := 4000/141
  let J := H*p^2 + 2*p*((1-p)*q) + K*((1-p)*q)^2 +
    b*(H*p+(1-p)*q)/2 + p*d/2 + (500/47)*d^2
  let X := 2*H*p+2*(1-2*p)*q-2*K*(1-p)*q^2+b*(H-q)/2+d/2
  let Y := (2*p+2*K*(1-p)*q+b/2)*(1-p)
  let Z := p/2+(1000/47)*d
  0 ≤ a ∧ 0 ≤ b ∧ A ≤ 1 ∧ c ≤ 1 ∧
    m^2 ≤ ((4291990799:ℝ)/10000000000)^2-l/(640017/100000) ∧
    M^2 ≤ ((4291990799:ℝ)/10000000000)^2-h/(640017/100000) ∧
    (o.ξ:ℝ) ≤ S*ξ ∧ (o.η:ℝ) ≤ S*η ∧
    (o.p:ℝ) ≤ S*X ∧ (o.q₁:ℝ) ≤ S*((1-A)*(1+b)) ∧
    (o.q₂:ℝ) ≤ S*((1-c)*a+(1-c)*Z) ∧ (o.q₃:ℝ) ≤ S*Y ∧
    (o.z:ℝ)-(cFixed:ℝ) ≤ S*(I+J-X*p-Y*q-Z*d)

theorem Aux.cast {B : Aux} {o : Offer} (h : B.meter o = true) : B.real o := by
  simp only [meter,decide_eq_true_eq,← Rat.cast_le (K:=ℝ)] at h
  unfold real
  simp only [qx,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_add,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat] at h
  exact h

#print axioms Aux.cast
end Response.SATSign.Tagged.Packing