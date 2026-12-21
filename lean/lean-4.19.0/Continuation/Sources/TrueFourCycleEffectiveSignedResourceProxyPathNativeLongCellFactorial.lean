module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeCoarseCell
public import TrueFourCycleEffectiveSignedResourceProxyPathHomogeneousBillsFactorial
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PreparedCalibration
open scoped Classical BigOperators Topology
noncomputable section

def effectiveProxyNativeLongCellEnvelope (D : ℝ) (L : ℕ) : ℝ :=
  (8*(16:ℝ)^L)*((L:ℝ)+1)^2*(Real.sqrt (1+2*D)+1)*
    ((paidWindowMass D 1)^L/((L/2).factorial:ℝ))

set_option maxHeartbeats 8500000 in
/-- Actual coarse pre-cut effective cell, uniformly in all physical
horizons. The estimate has the required D^(-L) and at least half the
factorial; it is valid before the log² selection. There is no relative
port-stability premise at this step. -/
theorem effective_proxy_actual_cone_long_cell_factorial :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (L v : ℕ) (xs : Fin (L+1)↪ℕ)
      (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
      (h : PrefixTrace (lowerCommonSteps n)),
      let g := host (physicalCompleteGraph n) h
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h → Eligible g T →
      (OwnedMarkedCore.cone v L xs).valid T g (roots 0).val →
      4*L≤nativeTerminalDepth n →
      (∀ i,nativeConeCanonicalHorizons roots t v xs i∈Icc (0:ℝ) 1) →
      0<lowerCommonD n →
      |nativeConeCanonicalEffectiveCell n T v xs roots t h|≤
        effectiveProxyNativeLongCellEnvelope (lowerCommonD n) L := by
  filter_upwards [effective_proxy_actual_cone_coarse_positive] with n hCoarse
  intro T L v xs roots t h g hGood hT hValid hDepth hTimes hD
  let D := lowerCommonD n
  let t' := nativeConeCanonicalHorizons roots t v xs
  let p := fun _ : EffectivePathLifeKey L=>effectiveProxyHomogeneousLife D
  let μ := fun _ : Fin L=>clockMeasure
  let C := (2:ℝ)^(Fintype.card (EffectivePathLifeKey L))
  let R := Real.sqrt (1+2*D)
  let q₀ := 1/R
  let V := (paidWindowMass D 1)^L/((L/2).factorial:ℝ)
  have hR : 0<R := Real.sqrt_pos.mpr (by positivity)
  have hQ : 0<q₀ := by unfold q₀; positivity
  have hRmos (a : ℝ) (ha : 0≤a) :
      1≤Real.sqrt (1+2*D*a) := by
    exact Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+2*D*a from le_add_of_nonneg_right (by positivity)))
  have hQ₁ : q₀≤1 := by
    unfold q₀
    exact (div_le_iff₀ hR).2 (by simpa only [one_mul,mul_one,R] using hRmos 1 (by norm_num))
  have hLower (a : ℝ) (ha : a∈Icc (0:ℝ) 1) :
      q₀≤offLifetimeTail (effectiveProxyHomogeneousLife D) a := by
    rw [effective_proxy_homogeneous_life_tail hD]
    unfold q₀ effectiveProxySafeProfile effectiveLinkPhysicalProfile
    rw [max_eq_right ha.1]
    refine one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (hRmos a ha.1)) (Real.sqrt_le_sqrt ?_)
    have H := mul_le_mul_of_nonneg_left ha.2 hD.le
    exact add_le_add le_rfl (by simpa only [mul_one,mul_assoc] using mul_le_mul_of_nonneg_left H (show (0:ℝ) ≤ 2 by norm_num))
  have hSafe : 0≤effectiveProxySafeProfile D (t' 2)∧effectiveProxySafeProfile D (t' 2)≤1 := by
    rw [←effective_proxy_homogeneous_life_tail hD]
    exact effective_lifetime_tail_bounds _ _
  obtain ⟨hJ,hB⟩ := effective_proxy_homogeneous_positive_bills_factorial L hD
    hQ hQ₁ hLower (t' 0) (t' 1)
  have hC : 1≤C := by unfold C; exact one_le_pow₀ (by norm_num)
  have hC₂ : C≤C^2 := by
    have H := mul_le_mul_of_nonneg_right hC (show 0≤C by linarith)
    simpa only [one_mul,sq] using H
  have hC' : 2*C^2=8*(16:ℝ)^L := by
    have hc : Fintype.card (EffectivePathLifeKey L)=2*L+1 := by
      simp only [EffectivePathLifeKey,Fintype.card_sum,Fintype.card_fin]
      omega
    unfold C
    rw [hc,pow_add,pow_mul]
    norm_num
    rw [mul_pow,←pow_mul]
    rw [show L*2=2*L by omega,pow_mul]
    ring
  have hJ0 : 0≤effectiveProxyPositiveMainBill μ p (t' 0) (t' 1) := by
    unfold effectiveProxyPositiveMainBill effectiveProxyProbeProbability
    positivity
  have hB0 : 0≤effectiveProxyIndepOverlapBill μ p (t' 0) (t' 1) := by
    unfold effectiveProxyIndepOverlapBill
    apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro l _
    split <;> positivity
  have hV : 0≤V := by
    unfold V paidWindowMass
    exact div_nonneg (pow_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (by positivity)) _) (by positivity)
  calc
    _ ≤ 2*effectiveProxySafeProfile D (t' 2)*
          (C*effectiveProxyPositiveMainBill μ p (t' 0) (t' 1)+
            C^2*effectiveProxyIndepOverlapBill μ p (t' 0) (t' 1)) :=
      hCoarse T L v xs roots t h hGood hT hValid hDepth hTimes hD
    _ ≤ 2*(C^2*(((2*(L:ℝ)+1)/q₀)*V)+C^2*(((L:ℝ)+1)^2*V)) := by
      refine mul_le_mul (by linarith only [hSafe.2]) (add_le_add ?_ ?_)
        (by positivity) (by norm_num)
      · exact (mul_le_mul_of_nonneg_right hC₂ hJ0).trans
          (mul_le_mul_of_nonneg_left hJ (by positivity))
      · exact mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (2*C^2)*((2*(L:ℝ)+1)*R+((L:ℝ)+1)^2)*V := by
      unfold q₀
      rw [div_div_eq_mul_div,div_one]
      ring
    _ ≤ _ := by
      unfold effectiveProxyNativeLongCellEnvelope
      rw [←hC']
      change (2*C^2)*((2*(L:ℝ)+1)*R+((L:ℝ)+1)^2)*V≤
        (2*C^2)*(((L:ℝ)+1)^2)*(R+1)*V
      rw [mul_assoc (2*C^2) (((L:ℝ)+1)^2) (R+1)]
      gcongr
      have H : 2*(L:ℝ)+1≤((L:ℝ)+1)^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right H hR.le]

#print axioms effective_proxy_actual_cone_long_cell_factorial
end
end JSP960.TrueFourCycle
