module

public import SATTaggedMeter
public import SATTaggedTransport
public import SATTaggedNet
@[expose] public section

/-! Reuse a single affine lower bound for the first two rows and the
site term. Every slope may be rounded down, including a negative one,
because the rule is written in nonnegative, not centered, coordinates. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Response.SAT Set Finset Real
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior
local notation "S" => 1000000000000

def charge₀ (b c : ℝ) :=
  affineCost (4000/141) b (pPilot 3) (qPilot 3) ((1-c)*qPilot 2) 0 0 0

theorem start_algebra (Γ : ChannelLaw) (a b A c : ℝ) :
    let p := pPilot 3
    let d := (1-c)*qPilot 2
    let q := qPilot 3
    firstCharge Γ a b A c =
      early Γ + mixed Γ 2 0 - priorMean + charge₀ b c +
      costP (4000/141) b p q d * rowP Γ 3 + (1-A)*(1+b)*unitCost Γ 1 +
      ((1-c)*a+(1-c)*costD p d)*unitCost Γ 2 + costQ (4000/141) b p q*unitCost Γ 3 := by
  simp only [firstCharge,charge₀,affineCost]
  ring

def Priced (o : Offer) (a b A c I X Y : ℝ) :=
    (o.ξ:ℝ) ≤ S*X ∧ (o.η:ℝ) ≤ S*Y ∧
    (o.p:ℝ) ≤ S*costP (4000/141) b (pPilot 3) (qPilot 3) ((1-c)*qPilot 2) ∧
    (o.q₁:ℝ) ≤ S*((1-A)*(1+b)) ∧
    (o.q₂:ℝ) ≤ S*((1-c)*a+(1-c)*costD (pPilot 3) ((1-c)*qPilot 2)) ∧
    (o.q₃:ℝ) ≤ S*costQ (4000/141) b (pPilot 3) (qPilot 3) ∧
    (o.z:ℝ)-(cFixed:ℝ) ≤ S*(I+charge₀ b c)

set_option maxHeartbeats 800000 in
theorem Priced.pay {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) (hm : 0.393 ≤ mixed Γ 2 0)
    {a b A c I X Y : ℝ} {o : Offer} (h : Priced o a b A c I X Y)
    (hI : I + X*R Γ 0 + Y*R Γ 1 ≤ early Γ + mixed Γ 2 0 - priorMean) :
    o.start Γ ≤ S * firstCharge Γ a b A c := by
  obtain ⟨hu,hv,hp,hx,hy,hz,h₀⟩ := h
  have hx' := mul_le_mul_of_nonneg_right hx (unit_nonneg hc hm (by decide : 0 < 1))
  have hy' := mul_le_mul_of_nonneg_right hy (unit_nonneg hc hm (by decide : 0 < 2))
  have hz' := mul_le_mul_of_nonneg_right hz (unit_nonneg hc hm (by decide : 0 < 3))
  have hp' := mul_le_mul_of_nonneg_right hp (row_nonneg Γ 3)
  have hu' := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ R Γ 0 from highBlueR_nonneg rate_pos.le Γ _ _)
  have hv' := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ R Γ 1 from highBlueR_nonneg rate_pos.le Γ _ _)
  rw [Offer.start,start_algebra]
  linarith only [hI,h₀,hx',hy',hz',hp',hu',hv']

def debit (a E z v l t m X Y : ℝ) :=
  origin2 a E z v l t + m - 0.4291995953 - X*l - Y*t

set_option maxHeartbeats 2000000 in
theorem Aux.as_price {o : Offer} {B : Aux} (hb : B.real o) :
    let E := ux B.e.h
    let a := 1-E
    let b := 1-2*E+ux B.g.l
    let A := 1-ux B.f.l
    let c := 1-2*ux B.f.l+ux B.h.h
    let r := (ux B.M-ux B.m)/(ux o.A-ux o.a)
    let s := (E-ux B.f.h)/(ux o.A-ux o.a)
    let X := slope1 a b s (ux B.z.l) + r
    let Y := slope2 a (ux B.z.l)
    0 ≤ a ∧ 0 ≤ b ∧ A ≤ 1 ∧ c ≤ 1 ∧
    (ux B.m)^2 ≤ (0.4291990799:ℝ)^2-ux o.a/6.40017 ∧
    (ux B.M)^2 ≤ (0.4291990799:ℝ)^2-ux o.A/6.40017 ∧
    Priced o a b A c (debit a E (ux B.z.l) (tangent o) (ux o.a) (ux o.t) (ux B.m) X Y) X Y := by
  have he : (1416008:ℝ)/10000000 = 0.1416008 := by norm_num
  have h₁ : (4291995953:ℝ)/10000000000 = 0.4291995953 := by norm_num
  have h₂ : (4291990799:ℝ)/10000000000 = 0.4291990799 := by norm_num
  have h₃ : (640017:ℝ)/100000 = 6.40017 := by norm_num
  simp only [real,he,h₁,h₂,h₃] at hb
  simp only [Priced,charge₀,affineCost,cost,costP,costQ,costD,debit,
    origin2,tangent,slope1,slope2,zero_sub,mul_neg,← sub_eq_add_neg]
  obtain ⟨h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := hb
  refine ⟨h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,?_⟩
  rw [show pPilot 3 = ux 59891597155 from rfl,
    show qPilot 3 = ux 2116784212 from rfl,show qPilot 2 = ux 2361659817 from rfl]
  linarith only [h₁₆]

#print axioms Aux.as_price
#print axioms Priced.pay
end Response.SATSign.Tagged.Packing