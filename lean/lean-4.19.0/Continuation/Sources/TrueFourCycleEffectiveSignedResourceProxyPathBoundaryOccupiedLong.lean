module

public import TrueFourCycleEffectiveMixedGrowthOccupied
public import TrueFourCycleEffectiveSignedPrefixOuterIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open scoped BigOperators Interval Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 5000000 in
/-- The absent arm is not assigned any independent phase volume.
After the occupied long-word flattening, the surviving exponent is
exactly e^U (up to the near-unit row correction), not e^(2U). -/
theorem effective_proxy_boundary_occupied_long
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) (k : ℕ)
    {p U d C : ℝ} (hp : 1≤p) (hU : 0≤U) (hd : 0≤d) (hC : 0≤C)
    (hCorr : (p-1)*U≤Real.log 2)
    (hFrow : ∀ t,effectiveTwoMarginals (F t) p)
    (hFlat : ∀ ts : List ℝ,ts.length=k+1 → ∀ i j,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod i j|≤d)
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (H : ℝ→Matrix I I ℝ) (hH : Continuous H)
    (hHC : ∀ s∈Icc 0 U,∀ j,columnAbs (H s) j≤C*Real.exp s) :
    let μ := volume.restrict (Icc (0:ℝ) U)
    let q := fun s=>(effectiveArmTotal F false s U-effectiveArmHead F false (k+1) s U)*H s
    effectiveOccupiedAbs M (effectiveEntryIntegral μ q) ≤
      2*((∑ i,∑ j,M i j)*d*C)*(U^(k+1)/((k+1).factorial:ℝ))*U*Real.exp U := by
  intro μ q
  have hp0 : 0≤p := zero_le_one.trans hp
  have hNorm (t) : ‖F t‖≤p := signed_operator_absolute_row_column _ hp0 (hFrow t).1 (hFrow t).2
  let σ := fun s : ℝ=>(s,U)
  have hσ : Continuous σ := continuous_id.prodMk continuous_const
  have hq : Continuous q :=
    ((((effective_arm_total_joint_continuous F hF false hp0 hNorm).comp hσ).sub
      ((effective_arm_head_joint_continuous F hF false (k+1)).comp hσ))).mul hH
  have hI (i j : I) : Integrable (fun s=>q s i j) μ :=
    ((continuous_apply j).comp ((continuous_apply i).comp hq)).continuousOn.integrableOn_compact isCompact_Icc
  let B := 2*((∑ i,∑ j,M i j)*d*C)*(U^(k+1)/((k+1).factorial:ℝ))*Real.exp U
  have hMass : 0≤∑ i,∑ j,M i j := sum_nonneg fun i _=>sum_nonneg fun j _=>hM i j
  have hPt (s : ℝ) (hs : s∈Icc 0 U) : effectiveOccupiedAbs M (q s)≤B := by
    have hG := effective_growth_tail_occupied_left F hF k hp0 hs.1 hs.2 hd hFrow hFlat M (H s) hM (hHC s hs)
    have hE : Real.exp (p*(U-s))*Real.exp s≤2*Real.exp U := by
      rw [←Real.exp_add,←Real.exp_log (by norm_num : 0<(2:ℝ)),←Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hs.1,hCorr]
    have hP : (U-s)^(k+1)/((k+1).factorial:ℝ)≤U^(k+1)/((k+1).factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1) _) (by positivity)
    refine hG.trans ?_
    calc
      _ = ((∑ i,∑ j,M i j)*d*C)*((U-s)^(k+1)/((k+1).factorial:ℝ))*
          (Real.exp (p*(U-s))*Real.exp s) := by ring
      _ ≤ ((∑ i,∑ j,M i j)*d*C)*(U^(k+1)/((k+1).factorial:ℝ))*
          (2*Real.exp U) := by
        gcongr
      _ = B := by unfold B; ring
  have hDom : ∀ᵐ s ∂μ,effectiveOccupiedAbs M (q s)≤B :=
    (ae_restrict_mem measurableSet_Icc).mono (fun s hs=>hPt s hs)
  refine (effective_occupied_abs_integral_le μ M q hI hM (fun _=>B) (integrable_const _) hDom).trans_eq ?_
  have hMassμ : μ.real univ=U := by
    unfold μ Measure.real
    rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hU]
  rw [integral_const,smul_eq_mul,hMassμ]
  unfold B
  ring

#print axioms effective_proxy_boundary_occupied_long
end
end JSP960.TrueFourCycle
