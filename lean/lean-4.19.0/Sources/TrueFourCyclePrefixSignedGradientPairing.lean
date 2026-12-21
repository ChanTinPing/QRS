module

public import TrueFourCyclePrefixSignedGradientRank
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter JSP960.CriticalQuery.FixedSample JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

theorem gradient_weighted_pairing_bound {I : Type*} [Fintype I]
    (grad Δ : I→ℝ) {G : ℝ} (hG : ∀ i, |grad i|≤G) :
    |∑ i, grad i*Δ i|≤G*∑ i, |Δ i| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hG i) (abs_nonneg _)

set_option maxHeartbeats 1800000 in
theorem native_C4_marginal_pairing_negligible {I : ℕ→Type*} [∀ n,Fintype (I n)]
    (base : ∀ n, OriginalRank n→Offer)
    (u v : ∀ n, OriginalRank n→I n→Fin n)
    (Δ : ∀ n, OriginalRank n→I n→ℝ) (η : ℝ)
    (hη : η<terminalUniformDegreeExponent/2)
    (hL : Tendsto (fun n=>prob (actualRankLaw (physicalCompleteOffers n))
      (fun r=>decide ((n:ℝ)^(1+η)<(∑ i, |Δ n r i|)))) atTop (𝓝 0)) :
    ∀ eps>0, Tendsto (fun n=>prob (actualRankLaw (physicalCompleteOffers n))
      (fun r=>decide (eps*(n:ℝ)^(3/2:ℝ) ≤
        |∑ i, nativeC4LeftGradient n r (base n r) (u n r i) (v n r i)*Δ n r i|))) atTop (𝓝 0) := by
  intro eps heps
  obtain ⟨C,hC,hBound⟩ := native_C4_prefix_gradient_rank_power
  let b := terminalUniformDegreeExponent/2
  have hb : 0<b := div_pos terminalUniformDegreeExponent_pos (by norm_num)
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hrho : Tendsto nativePrefixCenterRadius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hb).comp hCast
  have hδ : 0<b-η := sub_pos.mpr hη
  have hSmall := (((tendsto_rpow_neg_atTop hδ).comp hCast).const_mul C).eventually
    (eventually_lt_nhds (show C*0<eps by simpa using heps))
  have h0 : Tendsto (fun n : ℕ=>7*(n:ℝ)^(-1:ℝ)) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hCast).const_mul (7:ℝ))
  have h1 : Tendsto (fun n : ℕ=>4*(n:ℝ)^(-2:ℝ)) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (show (0:ℝ)<2 by norm_num)).comp hCast).const_mul (4:ℝ))
  have hSum := (((h0.add (hrho.const_mul (8:ℝ))).add h1).add hL)
  simp only [mul_zero,add_zero] at hSum
  refine squeeze_zero' (Eventually.of_forall ?_) ?_ hSum
  · intro n
    exact sum_nonneg fun r hr=>mul_nonneg ((actualRankLaw (physicalCompleteOffers n)).weight_nonneg r hr)
      (by unfold bit; split <;> norm_num)
  filter_upwards [hBound,hSmall,eventually_ge_atTop (1:ℕ)] with n hB hSmall hn
  let P := actualRankLaw (physicalCompleteOffers n)
  let N := (n:ℝ)
  let G := C*√N*nativePrefixCenterRadius n
  let A := fun r : OriginalRank n=>decide (∃ (a : Offer) (x y : Fin n), G < |nativeC4LeftGradient n r a x y|)
  let B := fun r : OriginalRank n=>decide (N^(1+η)<(∑ i, |Δ n r i|))
  let D := fun r : OriginalRank n=>decide (eps*N^(3/2:ℝ)≤
      |∑ i, nativeC4LeftGradient n r (base n r) (u n r i) (v n r i)*Δ n r i|)
  have hN : 0<N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
  have hG : 0≤G := by dsimp [G]; unfold nativePrefixCenterRadius; positivity
  have hGN : G*N^(1+η)<eps*N^(3/2:ℝ) := by
    have hE : G*N^(1+η)=(C*N^(-(b-η)))*N^(3/2:ℝ) := by
      unfold G nativePrefixCenterRadius
      rw [Real.sqrt_eq_rpow]
      change C*N^(1/2:ℝ)*N^(-b)*N^(1+η) = _
      simp only [mul_assoc,←Real.rpow_add hN]
      congr 2
      ring
    rw [hE]
    exact mul_lt_mul_of_pos_right hSmall (by positivity)
  change prob P D≤_
  refine (prob_mono_on P D (fun r=>A r || B r) ?_).trans
    ((finite_prob_or_bound P A B).trans (add_le_add_right hB _))
  intro r hr hD
  by_cases hA : A r=true
  · simp [hA]
  by_cases hB' : B r=true
  · simp [hB']
  exfalso
  have hG' (i : I n) : |nativeC4LeftGradient n r (base n r) (u n r i) (v n r i)|≤G :=
    le_of_not_gt (fun H=>hA (decide_eq_true ⟨base n r,u n r i,v n r i,H⟩))
  have hL' : (∑ i, |Δ n r i|)≤N^(1+η) :=
    le_of_not_gt (fun H=>hB' (decide_eq_true H))
  have hLt := ((gradient_weighted_pairing_bound _ (Δ n r) hG').trans
    (mul_le_mul_of_nonneg_left hL' hG)).trans_lt hGN
  exact (not_le_of_gt hLt) (of_decide_eq_true hD)

#print axioms native_C4_marginal_pairing_negligible
end
end JSP960.TrueFourCycle
