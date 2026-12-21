module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedRetainedFloor
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCentreNorm
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Matrix Finset
open scoped Classical BigOperators Topology
noncomputable section

/-- Coarse native host sizes suffice for the signed series tail.
No estimate in this lemma is used for the fixed-head correction or
as a bound on a signed occupied main term. -/
theorem effective_proxy_signed_anchor_tail_budget (B : ℝ) (o : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (I : Type) [Fintype I] [DecidableEq I],
      (Fintype.card I:ℝ)≤n →
      ∀ (M : Matrix I I ℝ),(∀ i j,M i j≤1) →
      ∀ U V H P : ℝ,U∈Icc 0 (Real.log (n:ℝ))→V∈Icc 0 (Real.log (n:ℝ))→
      0≤H→H≤32*(n:ℝ)^3→0≤P→P≤(n:ℝ)^2→
      let K := effectiveProxySignedTotalCut n
      let X := (Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H)*P
      (∑ i,∑ j,M i j)*((X+1)*(Real.exp (16*(U+V))/(2:ℝ)^(K-o+1)))≤(n:ℝ)^(-B) := by
  filter_upwards [effective_proxy_phase_tail_with_polynomial_host_factors 32 9 B o,
    effective_proxy_signed_total_cut_eventually_large o,eventually_ge_atTop (64:ℕ)]
    with n hTail hK hn
  intro I iF iD hI M hM U V H P hU hV hH hHcap hP hPcap K X
  have hn64 : (64:ℝ)≤n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by linarith
  have hn0 : 0≤(n:ℝ) := by linarith
  let N := (Fintype.card I:ℝ)
  have hN : 0≤N := by unfold N;positivity
  have hMass : (∑ i,∑ j,M i j)≤(n:ℝ)^2 := by
    calc
      _ ≤ ∑ _i : I,∑ _j : I,(1:ℝ) := sum_le_sum fun i _=>sum_le_sum fun j _=>hM i j
      _ = N^2 := by simp only [sum_const,card_univ,nsmul_eq_mul,N,mul_one,pow_two]
      _ ≤ _ := pow_le_pow_left₀ hN hI 2
  have hSqrt : Real.sqrt N≤n := by
    apply (Real.sqrt_le_iff.mpr ⟨hn0,?_⟩)
    exact hI.trans (by nlinarith only [mul_nonneg hn0 (sub_nonneg.mpr hn1)])
  have hId : ‖(1 : EffectiveEucEnd I)‖^2≤1 := by
    have hOne : ‖(1 : EffectiveEucEnd I)‖≤1 := by
      rw [ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
    exact (pow_le_pow_left₀ (norm_nonneg _) hOne 2).trans_eq (by norm_num)
  have hMass' : X≤32*(n:ℝ)^6 := by
    change Real.sqrt N*‖(1 : EffectiveEucEnd I)‖^2*H*P≤_
    have hJ : Real.sqrt N*‖(1 : EffectiveEucEnd I)‖^2≤n :=
      (mul_le_mul hSqrt hId (by positivity) hn0).trans_eq (by ring)
    have hJ' := mul_le_mul hJ hHcap hH hn0
    exact (mul_le_mul hJ' hPcap hP (by positivity)).trans_eq (by ring)
  have hX : 0≤X+1 := by unfold X;positivity
  have hN6 : (1:ℝ)≤(n:ℝ)^6 := one_le_pow₀ (n:=6) hn1
  have hStrong : (∑ i,∑ j,M i j)*(X+1)≤(n:ℝ)^9 := by
    calc
      _ ≤ (n:ℝ)^2*(33*(n:ℝ)^6) :=
        mul_le_mul hMass (by linarith only [hMass',hN6]) hX (by positivity)
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_right (show (33:ℝ)≤n by linarith)
          (show 0≤(n:ℝ)^8 by positivity)
        nlinarith only [H]
  rw [←mul_assoc]
  have hReal : (n:ℝ)^9=(n:ℝ)^(9:ℝ) := by norm_num [←Real.rpow_natCast]
  exact hTail K _ _ hK (hStrong.trans_eq hReal)
    (by linarith only [hU.2,hV.2])

#print axioms effective_proxy_signed_anchor_tail_budget
end
end JSP960.TrueFourCycle
