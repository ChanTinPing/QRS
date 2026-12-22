module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedTwoClockCut
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedOneClockCut
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedAnchorTailBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 1000000 in
/-- The exact common finite Dyson retained regions inherit the
native infinite-minus-head signed bounds at all actual anchors.
The positive post-rebase series tail costs an arbitrary power,
even allowing the crude n³ centre norms. -/
theorem effective_proxy_signed_finite_anchor_transfer (B : ℝ) (k₀ k₁ : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (V : Type) [Fintype V],(Fintype.card V:ℝ)≤n →
      ∀ (I : V→Type) [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)],
        (∀ v,(Fintype.card (I v):ℝ)≤n) →
      ∀ (M : ∀ v,Matrix (I v) (I v) ℝ), (∀ v x y,M v x y∈Icc (0:ℝ) 1) →
      ∀ (F : ∀ v,ℝ→EffectiveEucEnd (I v)),
        (∀ v,Continuous (F v)) → (∀ v z,‖F v z‖≤8) →
      ∀ (C₀ : ∀ v,ℝ×ℝ→Matrix (I v) (I v) ℝ) (C₁ : ∀ v,ℝ→Matrix (I v) (I v) ℝ),
        (∀ v,Continuous (C₀ v)) → (∀ v,Continuous (C₁ v)) →
      ∀ U∈Icc (0:ℝ) (Real.log (n:ℝ)),
        (∀ v z,z∈Icc 0 U ×ˢ Icc 0 U→‖effectiveMatrixCLM (C₀ v z)‖≤32*(n:ℝ)^3) →
        (∀ v z,z∈Icc 0 U→‖effectiveMatrixCLM (C₁ v z)‖≤32*(n:ℝ)^3) →
      let K := effectiveProxySignedTotalCut n
      let μ₀ := volume.restrict (Icc 0 U ×ˢ Icc 0 U)
      let μ₁ := volume.restrict (Icc 0 U)
      let P₀ (v : V) (p : ℕ×ℕ) := effectiveEntryIntegral μ₀ (fun z=>
        effectiveOperatorMatrix (orderedLinkDyson false z.1 (F v) (fun _=>1) p.1 U) *
        C₀ v z*(effectiveOperatorMatrix (orderedLinkDyson false z.2 (F v) (fun _=>1) p.2 U))ᵀ)
      let P₁ (v : V) (p : ℕ×ℕ) := effectiveEntryIntegral μ₁ (fun z=>
        effectiveOperatorMatrix (orderedLinkDyson false z (F v) (fun _=>1) p.1 U) *
        C₁ v z*(effectiveOperatorMatrix (orderedLinkDyson false z (F v) (fun _=>1) p.2 U))ᵀ)
      let A₀ := effectiveProxyTotalLengthPairs K 2\(range (k₀+1) ×ˢ range (k₀+1))
      let A₁ := effectiveProxyTotalLengthPairs K 1\(range (k₁+1) ×ˢ range (k₁+1))
      (∑ v,(effectiveOccupiedAbs (M v) (∑ p∈A₀,P₀ v p)+
            effectiveOccupiedAbs (M v) (∑ p∈A₁,P₁ v p)))≤
      (∑ v,(effectiveNativeMixedSpokeScore (F v) (M v) (C₀ v) k₀ U U+
            effectiveNativeMixedFaceScore (F v) (M v) (C₁ v) k₁ U U))+2*(n:ℝ)^(-B) := by
  classical
  filter_upwards [effective_proxy_signed_anchor_tail_budget (B+1) 2,
    effective_proxy_signed_anchor_tail_budget (B+1) 1,
    effective_proxy_signed_total_cut_eventually_large (2*(k₀+1)+2),
    effective_proxy_signed_total_cut_eventually_large (2*(k₁+1)+1),
    eventually_ge_atTop (1:ℕ)] with n hTail₀ hTail₁ hK₀ hK₁ hn
  intro V hVF hV I hIF hID hI M hM F hFc hFn C₀ C₁ hCc₀ hCc₁ U hU hC₀ hC₁ K μ₀ μ₁ P₀ P₁ A₀ A₁
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hn₀ : 0<(n:ℝ) := zero_lt_one.trans_le hn₁
  have hU' : U≤n := hU.2.trans ((Real.log_le_sub_one_of_pos hn₀).trans (by linarith))
  have hU₁ : U≤(n:ℝ)^2 :=
    hU'.trans (by nlinarith only [mul_nonneg hn₀.le (sub_nonneg.mpr hn₁)])
  have hU₂ : U*U≤(n:ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul hU' hU' hU.1 hn₀.le
  have hK₀' : 2*(k₀+1)+2≤K := by
    have H : ((2*(k₀+1)+2:ℕ):ℝ)≤K := by nlinarith only [hK₀,sq_nonneg (Real.log (n:ℝ))]
    exact_mod_cast H
  have hK₁' : 2*(k₁+1)+1≤K := by
    have H : ((2*(k₁+1)+1:ℕ):ℝ)≤K := by nlinarith only [hK₁,sq_nonneg (Real.log (n:ℝ))]
    exact_mod_cast H
  have hP₀ (v : V) :
      effectiveOccupiedAbs (M v) (∑ p∈A₀,P₀ v p)≤
        effectiveNativeMixedSpokeScore (F v) (M v) (C₀ v) k₀ U U+(n:ℝ)^(-(B+1)) := by
    have H := effective_proxy_signed_two_clock_cut (M v) (fun x y=>(hM v x y).1)
      (F v) (C₀ v) (hFc v) (hCc₀ v) hU.1 hU.1 (show (0:ℝ)≤8 by norm_num)
      (show 0≤32*(n:ℝ)^3 by positivity) (hFn v) (hC₀ v) K k₀ hK₀'
    rw [show (2:ℝ)*8=16 by norm_num] at H
    exact H.trans (add_le_add_right
      (hTail₀ (I v) (hI v) (M v) (fun x y=>(hM v x y).2) U U (32*(n:ℝ)^3) (U*U)
        hU hU (by positivity) le_rfl (mul_nonneg hU.1 hU.1) hU₂) _)
  have hP₁ (v : V) :
      effectiveOccupiedAbs (M v) (∑ p∈A₁,P₁ v p)≤
        effectiveNativeMixedFaceScore (F v) (M v) (C₁ v) k₁ U U+(n:ℝ)^(-(B+1)) := by
    have H := effective_proxy_signed_one_clock_cut (M v) (fun x y=>(hM v x y).1)
      (F v) (C₁ v) (hFc v) (hCc₁ v) hU.1 hU.1 (show (0:ℝ)≤8 by norm_num)
      (show 0≤32*(n:ℝ)^3 by positivity) (hFn v)
      (by simpa only [min_self] using hC₁ v) K k₁ hK₁'
    simp only [min_self] at H
    rw [show (2:ℝ)*8=16 by norm_num] at H
    exact H.trans (add_le_add_right
      (hTail₁ (I v) (hI v) (M v) (fun x y=>(hM v x y).2) U U (32*(n:ℝ)^3) U
        hU hU (by positivity) le_rfl hU.1 hU₁) _)
  have hSum := sum_le_sum (s:= (univ : Finset V)) (fun v _=>add_le_add (hP₀ v) (hP₁ v))
  have hFactor : (n:ℝ)*(n:ℝ)^(-(B+1))=(n:ℝ)^(-B) := by
    calc
      _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(B+1)) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hn₀];congr 1;ring
  have hR := mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg hn₀.le (-(B+1)))
  rw [hFactor] at hR
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hSum ⊢
  linarith only [hSum,hR]

#print axioms effective_proxy_signed_finite_anchor_transfer
end
end JSP960.TrueFourCycle
