module

public import TrueFourCycleEffectiveMixedGrowthOccupied
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set MeasureTheory Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1800000 in
theorem effective_mixed_occupied_positive_spoke_long
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) (k : ℕ)
    {p d c U V : ℝ} (hp : 1≤p) (hd : 0≤d) (hc : 0≤c) (hU : 0≤U) (hV : 0≤V)
    (hCorr : (p-1)*(U+V)≤Real.log 2)
    (hFrow : ∀ t,effectiveTwoMarginals (F t) p)
    (hFlat : ∀ ts : List ℝ,ts.length=k+1 → ∀ i j,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod i j|≤d)
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j) (hSym : ∀ i j,M i j=M j i)
    (H : ℝ×ℝ→Matrix I I ℝ) (hH : Continuous H)
    (hHC : ∀ z∈Icc 0 U ×ˢ Icc 0 V,
      (∀ j,columnAbs (H z) j≤c*Real.exp (min z.1 z.2)) ∧
      ∀ i,rowAbs (H z) i≤c*Real.exp (min z.1 z.2)) :
    let K := Icc 0 U ×ˢ Icc 0 V
    let f := fun z : ℝ×ℝ=>
      effectiveArmTotal F false z.1 U*H z*(effectiveArmTotal F false z.2 V)ᵀ -
        effectiveArmHead F false (k+1) z.1 U*H z*(effectiveArmHead F false (k+1) z.2 V)ᵀ
    effectiveOccupiedAbs M (effectiveEntryIntegral (volume.restrict K) f) ≤
      8*((∑ i,∑ j,M i j)*d*c)*
        ((U^(k+1)/((k+1).factorial:ℝ))+(V^(k+1)/((k+1).factorial:ℝ)))*Real.exp (U+V) := by
  intro K f
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hP : 0≤p := zero_le_one.trans hp
  have hNorm : ∀ t,‖F t‖≤p := fun t=>signed_operator_absolute_row_column _ hP (hFrow t).1 (hFrow t).2
  have ht : Continuous (fun X : Matrix I I ℝ=>Xᵀ) :=
    continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  let L := fun z : ℝ×ℝ=>effectiveArmTotal F false z.1 U
  let A₀ := fun z : ℝ×ℝ=>effectiveArmHead F false (k+1) z.1 U
  let R := fun z : ℝ×ℝ=>(effectiveArmTotal F false z.2 V)ᵀ
  let B₀ := fun z : ℝ×ℝ=>(effectiveArmHead F false (k+1) z.2 V)ᵀ
  have hE := effective_arm_total_joint_continuous F hF false hP hNorm
  have hHead := effective_arm_head_joint_continuous F hF false (k+1)
  have hLc : Continuous L := hE.comp (continuous_fst.prodMk continuous_const)
  have hAc : Continuous A₀ := hHead.comp (continuous_fst.prodMk continuous_const)
  have hRc : Continuous R := ht.comp (hE.comp (continuous_snd.prodMk continuous_const))
  have hBc : Continuous B₀ := ht.comp (hHead.comp (continuous_snd.prodMk continuous_const))
  have hf : Continuous f := ((hLc.mul hH).mul hRc).sub ((hAc.mul hH).mul hBc)
  have hI (i j) : Integrable (fun z=>f z i j) (volume.restrict K) :=
    ((continuous_apply j).comp ((continuous_apply i).comp hf)).continuousOn.integrableOn_compact hK
  let c₁ := ((∑ i,∑ j,M i j)*d*c)*
    ((U^(k+1)/((k+1).factorial:ℝ))+(V^(k+1)/((k+1).factorial:ℝ)))
  have hc₁ : 0≤c₁ := by
    have hx : 0≤∑ i,∑ j,M i j := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hM i j))
    unfold c₁
    positivity
  let q := fun z : ℝ×ℝ=>Real.exp (U-z.1)*Real.exp (V-z.2)*Real.exp (min z.1 z.2)
  have hq : Continuous q :=
    (((Real.continuous_exp.comp (continuous_const.sub continuous_fst)).mul
      (Real.continuous_exp.comp (continuous_const.sub continuous_snd))).mul
      (Real.continuous_exp.comp (continuous_fst.min continuous_snd)))
  have hqI : Integrable q (volume.restrict K) := hq.continuousOn.integrableOn_compact hK
  have hBound (z) (hz : z∈K) : effectiveOccupiedAbs M (f z)≤2*c₁*q z := by
    let l := U-z.1
    let r := V-z.2
    let Hc := c*Real.exp (min z.1 z.2)
    have hl : 0≤l := sub_nonneg.mpr hz.1.2
    have hr : 0≤r := sub_nonneg.mpr hz.2.2
    have hHc : 0≤Hc := by unfold Hc; positivity
    have hR (j) : columnAbs (R z) j≤Real.exp (p*r) :=
      (effective_dyson_absolute_evolution_marginals F hF hz.2.2 hP hFrow).1 j
    have hA (i) : rowAbs (A₀ z) i≤Real.exp (p*l) :=
      (effective_growth_head_marginals_left F hF (k+1) hP hz.1.2 hFrow).1 i
    have H₁ := effective_growth_tail_occupied_left F hF k hP hz.1.1 hz.1.2 hd hFrow hFlat M (H z*R z) hM
      (effective_column_budget_matrix_mul _ _ hHc (hHC z hz).1 hR)
    have H₂ := effective_growth_tail_occupied_transposed F hF k hP hz.2.1 hz.2.2 hd hFrow hFlat M (A₀ z*H z) hM hSym
      (effective_row_budget_matrix_mul _ _ hHc hA (hHC z hz).2)
    have hPoint := (effective_occupied_two_arm_long_split M (L z) (A₀ z) (H z) (R z) (B₀ z) hM).trans
      (add_le_add H₁ H₂)
    have hV₁ : l^(k+1)/((k+1).factorial:ℝ)≤U^(k+1)/((k+1).factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hl (sub_le_self _ hz.1.1) _) (by positivity)
    have hV₂ : r^(k+1)/((k+1).factorial:ℝ)≤V^(k+1)/((k+1).factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hr (sub_le_self _ hz.2.1) _) (by positivity)
    have hMass0 : 0≤(∑ i,∑ j,M i j)*d := mul_nonneg
      (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hM i j))) hd
    have hL₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV₁ (Real.exp_nonneg (p*l))) hMass0)
      (mul_nonneg hHc (Real.exp_nonneg (p*r)))
    have hL₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV₂ (Real.exp_nonneg (p*r))) hMass0)
      (mul_nonneg (Real.exp_nonneg (p*l)) hHc)
    have he : Real.exp (p*l)*Real.exp (p*r)≤2*(Real.exp l*Real.exp r) := by
      rw [←Real.exp_add,←Real.exp_add,←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : l+r≤U+V := by unfold l r; linarith [hz.1.1,hz.2.1]
      nlinarith only [hCorr,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp)]
    refine hPoint.trans ((add_le_add hL₁ hL₂).trans ?_)
    calc
      _ = c₁*(Real.exp (p*l)*Real.exp (p*r))*Real.exp (min z.1 z.2) := by
        unfold c₁ Hc
        ring
      _ ≤ _ := by
        unfold q
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc₁)
          (Real.exp_nonneg (min z.1 z.2))
        unfold l r at h
        convert h using 1; ring
  have h := effective_occupied_abs_integral_le (volume.restrict K) M f hI hM
    (fun z=>2*c₁*q z) (hqI.const_mul _) ((ae_restrict_mem hK.measurableSet).mono hBound)
  rw [MeasureTheory.integral_const_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (effective_mixed_positive_spoke_exp_rectangle hU hV)
     (by positivity : 0≤2*c₁)).trans_eq ?_)
  unfold c₁
  ring

#print axioms effective_mixed_occupied_positive_spoke_long
end
end JSP960.TrueFourCycle

