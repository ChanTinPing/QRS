module

public import CriticalQueryTrueResidualForestNativeCoreTunedSlice
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_true_hole_core_relative_exact_quota (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (K : Finset ℕ) (M k : ℕ) (hk : k≤H.card) (hN : 0<H.card)
    (x lam B C μ Λ Δ : ℝ) (φ : H→ℝ) (hx : 0≤x) (hx₁ : x≤1)
    (hlam : 0<lam) (hB : 0≤B) (hC : 0≤C) (hΛ : 0≤Λ)
    (hφ : ∀ y,1/2≤φ y ∧ φ y≤2)
    (hev : ∀ y : H,(∑ z : H,forestAdjMatrix G y z*φ z)=lam*φ y)
    (hM : ∀ l∈K,l≤M)
    (hCo : ∀ y z : V,y≠z→ residualRawTwoWalks G y z≤B)
    (h3 : ∀ y z,forestKernelIterate univ (forestAdjMatrix G) (forestPointAtom z) 3 y≤C)
    (qLo qHi Ahi : ℝ)
    (heLo : qLo=(k:ℝ)/(H.card:ℝ)*(1-x)) (heHi : qHi=(k:ℝ)/(H.card:ℝ)*(1+x))
    (hRates : ∀ q : ℝ,q=qLo ∨ q=qHi → 0<q ∧ q≤1/2 ∧ q*lam<1)
    (hA : ∀ q : ℝ,q=qLo ∨ q=qHi → q*B+(16*C/(q*lam^3))/(1-q*lam)≤Ahi)
    (hSmall : 2*(M:ℝ)^2*Ahi≤1/2)
    (hM2 : ∀ q : ℝ,q=qLo ∨ q=qHi →
      ∑ F∈forestCoreCatalogLengths (G.comap (Subtype.val : H→V)) K,(F.card:ℝ)^2*q^F.card≤Λ)
    (hClose : ∀ q : ℝ,q=qLo ∨ q=qHi →
      |(∑ F∈forestCoreCatalogLengths (G.comap (Subtype.val : H→V)) K,q^F.card)-μ|≤Δ) :
    let Q := forestCoreCatalogLengths (G.comap (Subtype.val : H→V)) K
    let P := sliceMean (univ:Finset H) k (forestSliceNoCore Q)
    let e := Real.exp (μ-(k:ℝ)*x^2/8)
    Real.exp (-(Δ+2*qHi^3*Λ))-e ≤ Real.exp μ*P ∧
      Real.exp μ*P ≤ Real.exp (Δ+8*Ahi*Λ)+e := by
  have hcast : Fintype.card H=H.card := Fintype.card_coe H
  let g := G.comap (Subtype.val : H→V)
  let Q := forestCoreCatalogLengths g K
  let A (q : ℝ) := q*B+(16*C/(q*lam^3))/(1-q*lam)
  have hP (q : ℝ) (hq : q=qLo ∨ q=qHi) :=
    forest_true_hole_core_explicit_error G H K M q lam B C Λ φ (hRates q hq).1
      (hRates q hq).2.1 hlam hB hC (hRates q hq).2.2 hφ hev hM hCo h3
      ((mul_le_mul_of_nonneg_left (hA q hq) (by positivity)).trans hSmall) (hM2 q hq)
  have hL := hP qLo (Or.inl rfl)
  have hU := hP qHi (Or.inr rfl)
  have hlow : Real.exp (-μ-(Δ+2*qHi^3*Λ))≤Real.exp (-(∑ F∈Q,qHi^F.card)-2*qHi^3*Λ) := by
    apply Real.exp_le_exp.mpr
    have h := (abs_le.mp (hClose qHi (Or.inr rfl))).2
    change (∑ F∈Q,qHi^F.card)-μ≤Δ at h
    linarith only [h]
  have hhigh : Real.exp (-(∑ F∈Q,qLo^F.card)+8*A qLo*Λ)≤Real.exp (-μ+(Δ+8*Ahi*Λ)) := by
    apply Real.exp_le_exp.mpr
    have h := (abs_le.mp (hClose qLo (Or.inl rfl))).1
    change -Δ≤(∑ F∈Q,qLo^F.card)-μ at h
    have h' := mul_le_mul_of_nonneg_right (hA qLo (Or.inl rfl)) (show 0≤8*Λ by positivity)
    change A qLo*(8*Λ)≤_ at h'
    linarith only [h,h']
  exact forest_slice_core_from_tuned_iid g K k (by simpa only [hcast]) (by simpa only [hcast])
    x μ (Δ+2*qHi^3*Λ) (Δ+8*Ahi*Λ) hx hx₁ qLo qHi
    (by simpa only [hcast]) (by simpa only [hcast])
    (hRates qLo (Or.inl rfl)).1.le ((hRates qLo (Or.inl rfl)).2.1.trans (by norm_num))
    (hRates qHi (Or.inr rfl)).1.le ((hRates qHi (Or.inr rfl)).2.1.trans (by norm_num))
    (hlow.trans hU.1) (hL.2.trans hhigh)

#print axioms forest_true_hole_core_relative_exact_quota
end
end JSP960.CriticalQuery.FixedSample
