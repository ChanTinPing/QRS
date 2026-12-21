module

-- Unverified source: factor out L1 for both actual independent marginal changes.
public import TrueFourCycleIndependentTwoSidedCompare
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section

def twoSideTransportCoefficient (q δ a c U R d₂ : ℝ) : ℝ :=
  4*(q*a+c*U)+8*(a*δ+c*R)+3*(d₂+1)*δ^2*R+
    2*(2*a+(2*q+δ)*R)*(2*q+δ)+4*(q+δ)^3

theorem two_side_sqrt_mul_amgm {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    4*Real.sqrt (a*b)≤2*a+2*b := by
  have hN : 0≤(a+b)/2 := by positivity
  have hSq : a*b≤((a+b)/2)^2 := by nlinarith only [sq_nonneg (a-b)]
  have h := Real.sqrt_le_sqrt hSq
  rw [Real.sqrt_sq hN] at h
  linarith only [h]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem two_side_signedC4_finite_linear (B E : Matrix I I ℝ) (s : I→I→Bool)
    (hB : ∀ u v,B u v=B v u) (hE : ∀ u v,E u v=E v u)
    (hB₀ : ∀ u,B u u=0) (hE₀ : ∀ u,E u u=0)
    (hSupp : ∀ u v,s u v=false→E u v=0)
    {q δ a c U R d₂ : ℝ}
    (hq₀ : 0≤q) (hδ₀ : 0≤δ) (ha₀ : 0≤a) (hc₀ : 0≤c)
    (hR₀ : 0≤R) (hd₂ : 0≤d₂)
    (hq : ∀ u v,|B u v|≤q) (hδ : ∀ u v,|E u v|≤δ)
    (ha : ∀ u,|(B^2) u u|≤a) (hc : ∀ u v,u≠v→|(B^2) u v|≤c)
    (hU : ∀ u,twoSideRowMass B u≤U) (hR : ∀ u,twoSideRowMass E u≤R)
    (hD₂ : ∀ u v,u≠v→(((Finset.univ : Finset I).filter
      (fun w=>s u w=true ∧ s v w=true)).card:ℝ)≤d₂) :
    8*|signedC4 (B+E)-signedC4 B|≤
      twoSideTransportCoefficient q δ a c U R d₂*twoSideTotalMass E := by
  let L := twoSideTotalMass E
  let K := (a*δ+c*R)*L
  let J := (d₂+1)*δ^2*R*L
  have hL : 0≤L := by unfold L twoSideTotalMass twoSideRowMass; positivity
  have hK : 0≤K := by unfold K; positivity
  have hJ : 0≤J := by unfold J; positivity
  have hR := two_side_signedC4_finite_compare B E s hB hE hB₀ hE₀ hSupp
    hq₀ hδ₀ ha₀ hc₀ hR₀ hd₂ hq hδ ha hc hU hR hD₂
  dsimp only at hR
  have hAM := two_side_sqrt_mul_amgm hK hJ
  change _≤twoSideTransportCoefficient q δ a c U R d₂*L
  have hf : twoSideTransportCoefficient q δ a c U R d₂*L =
      4*((q*a+c*U)*L)+6*K+(2*K+2*J)+J+
      2*(2*a+(2*q+δ)*R)*(2*q+δ)*L+4*(q+δ)^3*L := by
    unfold twoSideTransportCoefficient K J
    ring
  rw [hf]
  dsimp only [K,J,L] at hAM ⊢
  linarith only [hR,hAM]

#print axioms two_side_signedC4_finite_linear
end
end JSP960.TrueFourCycle
