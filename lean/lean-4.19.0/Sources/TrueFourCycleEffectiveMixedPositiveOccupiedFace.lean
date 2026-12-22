module

public import TrueFourCycleEffectiveMixedPositiveOccupiedSpoke
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set MeasureTheory Finset
open scoped BigOperators Interval
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1800000 in
theorem effective_mixed_occupied_positive_face_long
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) (k : ℕ)
    {p d c U V : ℝ} (hp : 1≤p) (hd : 0≤d) (hc : 0≤c) (hU : 0≤U) (hV : 0≤V)
    (hCorr : (p-1)*(U+V)≤Real.log 2)
    (hFrow : ∀ t,effectiveTwoMarginals (F t) p)
    (hFlat : ∀ ts : List ℝ,ts.length=k+1 → ∀ i j,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod i j|≤d)
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j) (hSym : ∀ i j,M i j=M j i)
    (H : ℝ→Matrix I I ℝ) (hH : Continuous H)
    (hHC : ∀ s∈Icc 0 (min U V),
      (∀ j,columnAbs (H s) j≤c*Real.exp s) ∧ ∀ i,rowAbs (H s) i≤c*Real.exp s) :
    let K := Icc 0 (min U V)
    let f := fun s : ℝ=>
      effectiveArmTotal F false s U*H s*(effectiveArmTotal F false s V)ᵀ -
        effectiveArmHead F false (k+1) s U*H s*(effectiveArmHead F false (k+1) s V)ᵀ
    effectiveOccupiedAbs M (effectiveEntryIntegral (volume.restrict K) f) ≤
      2*((∑ i,∑ j,M i j)*d*c)*
        ((U^(k+1)/((k+1).factorial:ℝ))+(V^(k+1)/((k+1).factorial:ℝ)))*Real.exp (U+V) := by
  intro K f
  have hK : IsCompact K := isCompact_Icc
  have hP : 0≤p := zero_le_one.trans hp
  have hNorm : ∀ t,‖F t‖≤p := fun t=>signed_operator_absolute_row_column _ hP (hFrow t).1 (hFrow t).2
  have ht : Continuous (fun X : Matrix I I ℝ=>Xᵀ) :=
    continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  let L := fun s : ℝ=>effectiveArmTotal F false s U
  let A₀ := fun s : ℝ=>effectiveArmHead F false (k+1) s U
  let R := fun s : ℝ=>(effectiveArmTotal F false s V)ᵀ
  let B₀ := fun s : ℝ=>(effectiveArmHead F false (k+1) s V)ᵀ
  have hE := effective_arm_total_joint_continuous F hF false hP hNorm
  have hHead := effective_arm_head_joint_continuous F hF false (k+1)
  have hLc : Continuous L := hE.comp (continuous_id.prodMk continuous_const)
  have hAc : Continuous A₀ := hHead.comp (continuous_id.prodMk continuous_const)
  have hRc : Continuous R := ht.comp (hE.comp (continuous_id.prodMk continuous_const))
  have hBc : Continuous B₀ := ht.comp (hHead.comp (continuous_id.prodMk continuous_const))
  have hf : Continuous f := ((hLc.mul hH).mul hRc).sub ((hAc.mul hH).mul hBc)
  have hI (i j) : Integrable (fun s=>f s i j) (volume.restrict K) :=
    ((continuous_apply j).comp ((continuous_apply i).comp hf)).continuousOn.integrableOn_compact hK
  let c₁ := ((∑ i,∑ j,M i j)*d*c)*
    ((U^(k+1)/((k+1).factorial:ℝ))+(V^(k+1)/((k+1).factorial:ℝ)))
  have hMass0 : 0≤(∑ i,∑ j,M i j)*d := mul_nonneg
    (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hM i j))) hd
  have hc₁ : 0≤c₁ := by unfold c₁; positivity
  let q := fun s : ℝ=>Real.exp (-s)
  have hq : Continuous q := Real.continuous_exp.comp continuous_neg
  have hqI : Integrable q (volume.restrict K) := hq.continuousOn.integrableOn_compact hK
  have hBound (s) (hs : s∈K) : effectiveOccupiedAbs M (f s)≤(2*c₁*Real.exp (U+V))*q s := by
    have hSU := hs.2.trans (min_le_left U V)
    have hSV := hs.2.trans (min_le_right U V)
    let l := U-s
    let r := V-s
    let Hc := c*Real.exp s
    have hl : 0≤l := sub_nonneg.mpr hSU
    have hr : 0≤r := sub_nonneg.mpr hSV
    have hHc : 0≤Hc := by unfold Hc; positivity
    have hR (j) : columnAbs (R s) j≤Real.exp (p*r) :=
      (effective_dyson_absolute_evolution_marginals F hF hSV hP hFrow).1 j
    have hA (i) : rowAbs (A₀ s) i≤Real.exp (p*l) :=
      (effective_growth_head_marginals_left F hF (k+1) hP hSU hFrow).1 i
    have H₁ := effective_growth_tail_occupied_left F hF k hP hs.1 hSU hd hFrow hFlat M (H s*R s) hM
      (effective_column_budget_matrix_mul _ _ hHc (hHC s hs).1 hR)
    have H₂ := effective_growth_tail_occupied_transposed F hF k hP hs.1 hSV hd hFrow hFlat M (A₀ s*H s) hM hSym
      (effective_row_budget_matrix_mul _ _ hHc hA (hHC s hs).2)
    have hPoint := (effective_occupied_two_arm_long_split M (L s) (A₀ s) (H s) (R s) (B₀ s) hM).trans
      (add_le_add H₁ H₂)
    have hV₁ : l^(k+1)/((k+1).factorial:ℝ)≤U^(k+1)/((k+1).factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hl (sub_le_self _ hs.1) _) (by positivity)
    have hV₂ : r^(k+1)/((k+1).factorial:ℝ)≤V^(k+1)/((k+1).factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hr (sub_le_self _ hs.1) _) (by positivity)
    have hL₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV₁ (Real.exp_nonneg (p*l))) hMass0)
      (mul_nonneg hHc (Real.exp_nonneg (p*r)))
    have hL₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV₂ (Real.exp_nonneg (p*r))) hMass0)
      (mul_nonneg (Real.exp_nonneg (p*l)) hHc)
    have he : Real.exp (p*l)*Real.exp (p*r)*Real.exp s ≤
        2*(Real.exp (U+V)*Real.exp (-s)) := by
      rw [←Real.exp_add,←Real.exp_add,←Real.exp_add,
        ←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : l+r≤U+V := by unfold l r; linarith [hs.1]
      dsimp [l,r] at *
      nlinarith only [hCorr,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp)]
    refine hPoint.trans ((add_le_add hL₁ hL₂).trans ?_)
    calc
      _ = c₁*(Real.exp (p*l)*Real.exp (p*r)*Real.exp s) := by
        unfold c₁ Hc
        ring
      _ ≤ _ := by
        unfold q
        convert (mul_le_mul_of_nonneg_left he hc₁) using 1; ring
  have h := effective_occupied_abs_integral_le (volume.restrict K) M f hI hM
    (fun s=>(2*c₁*Real.exp (U+V))*q s) (hqI.const_mul _) ((ae_restrict_mem hK.measurableSet).mono hBound)
  rw [MeasureTheory.integral_const_mul] at h
  have hQ : (∫ s,q s ∂volume.restrict K)≤1 := by
    have hh : 0 ≤ min U V := le_min hU hV
    unfold K q
    have hf (s : ℝ) : HasDerivAt (fun t : ℝ=>-t) (-1) s := by
      change HasDerivAt ((-id) : ℝ → ℝ) (-1) s
      exact (hasDerivAt_id s).neg
    have hS := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=min U V)
      (f:=fun s : ℝ=>-s) (f':=fun _=>(-1:ℝ)) (g:=Real.exp) (fun s _=>hf s)
      continuous_const.continuousOn Real.continuous_exp
    change (∫ (s : ℝ) in (0:ℝ)..(min U V),Real.exp (-s)*(-1)) = _ at hS
    simp only [mul_neg,mul_one,intervalIntegral.integral_neg,neg_zero,integral_exp,Real.exp_zero] at hS
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hh]
    linarith [Real.exp_pos (-(min U V))]
  refine h.trans ((mul_le_mul_of_nonneg_left hQ (by positivity : 0≤2*c₁*Real.exp (U+V))).trans_eq ?_)
  unfold c₁
  ring

#print axioms effective_mixed_occupied_positive_face_long
end
end JSP960.TrueFourCycle

