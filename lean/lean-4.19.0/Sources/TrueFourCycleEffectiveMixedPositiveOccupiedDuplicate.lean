module

public import TrueFourCycleEffectiveMixedPositiveOccupiedSpoke
public import TrueFourCycleEffectiveMixedDuplicateShortFactor
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set MeasureTheory Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1800000 in
theorem effective_mixed_occupied_positive_duplicate_long
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) (K k : ℕ)
    {p d U V : ℝ} (hp : 1≤p) (hd : 0≤d) (hU : 0≤U) (hV : 0≤V)
    (hCorr : (p-1)*(U+V)≤Real.log 2)
    (hFrow : ∀ t,effectiveTwoMarginals (F t) p)
    (hFlat : ∀ ts : List ℝ,ts.length=K+1 → ∀ i j,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod i j|≤d)
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j) (hSym : ∀ i j,M i j=M j i)
    (A W : ℝ→Matrix I I ℝ) {q b : ℝ} (hq : 0≤q) (hb : 0≤b)
    (hA : ∀ t i j,|A t i j|≤q)
    (hWr : ∀ t i,rowAbs (W t) i≤b) (hWc : ∀ t j,columnAbs (W t) j≤b) :
    let μ := (effectiveOrderedPhaseMeasure (k+1) U).prod (effectiveOrderedPhaseMeasure (k+1) V)
    let D := fun z : (Fin (k+1)→ℝ)×(Fin (k+1)→ℝ) =>
      effectiveDuplicatePathProduct A W (k+1) z.1 (fun j=>z.2 j.rev)
    let f := fun z=>
      effectiveArmTotal F false (z.1 0) U*D z*(effectiveArmTotal F false (z.2 0) V)ᵀ -
        effectiveArmHead F false (K+1) (z.1 0) U*D z*(effectiveArmHead F false (K+1) (z.2 0) V)ᵀ
    (∀ i j,Integrable (fun z=>f z i j) μ) →
    effectiveOccupiedAbs M (effectiveEntryIntegral μ f) ≤
      2*((∑ i,∑ j,M i j)*d)*
      (U^(K+1)/((K+1).factorial:ℝ)+V^(K+1)/((K+1).factorial:ℝ))*
      Real.exp (U+V)*((q*b*U*V)^(k+1)/((k+1).factorial:ℝ)^2) := by
  intro μ D f hI
  let X := (Fin (k+1)→ℝ)×(Fin (k+1)→ℝ)
  let L := fun z : X=>effectiveArmTotal F false (z.1 0) U
  let A₀ := fun z : X=>effectiveArmHead F false (K+1) (z.1 0) U
  let R := fun z : X=>(effectiveArmTotal F false (z.2 0) V)ᵀ
  let B₀ := fun z : X=>(effectiveArmHead F false (K+1) (z.2 0) V)ᵀ
  let b₀ := (q*b)^(k+1)
  let c := (∑ i,∑ j,M i j)*d
  let v₁ := U^(K+1)/((K+1).factorial:ℝ)
  let v₂ := V^(K+1)/((K+1).factorial:ℝ)
  let C := 2*c*(v₁+v₂)*Real.exp (U+V)*b₀
  have hb₀ : 0≤b₀ := by unfold b₀; positivity
  have hc : 0≤c := mul_nonneg
    (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hM i j))) hd
  have hp₀ : 0≤p := zero_le_one.trans hp
  have hBound : ∀ᵐ z : X ∂μ, effectiveOccupiedAbs M (f z)≤C := by
    filter_upwards [effective_duplicate_two_order_support k U V] with z hz
    let l := U-z.1 0
    let r := V-z.2 0
    have hl : 0≤l := sub_nonneg.mpr hz.2.1
    have hr : 0≤r := sub_nonneg.mpr hz.2.2.2
    have hD := effective_duplicate_path_product_marginals A W hb hq hA hWr hWc (k+1) z.1
      (fun j=>z.2 j.rev)
    have hR (j) : columnAbs (R z) j≤Real.exp (p*r) :=
      (effective_dyson_absolute_evolution_marginals F hF hz.2.2.2 hp₀ hFrow).1 j
    have hL (i) : rowAbs (A₀ z) i≤Real.exp (p*l) :=
      (effective_growth_head_marginals_left F hF (K+1) hp₀ hz.2.1 hFrow).1 i
    have H₁ := effective_growth_tail_occupied_left F hF K hp₀ hz.1 hz.2.1 hd hFrow hFlat M (D z*R z) hM
      (effective_column_budget_matrix_mul _ _ hb₀ hD.2 hR)
    have H₂ := effective_growth_tail_occupied_transposed F hF K hp₀ hz.2.2.1 hz.2.2.2 hd hFrow hFlat
      M (A₀ z*D z) hM hSym (effective_row_budget_matrix_mul _ _ hb₀ hL hD.1)
    have hPoint := (effective_occupied_two_arm_long_split M (L z) (A₀ z) (D z) (R z) (B₀ z) hM).trans
      (add_le_add H₁ H₂)
    have hV₁ : l^(K+1)/((K+1).factorial:ℝ)≤v₁ :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hl (sub_le_self _ hz.1) _) (by positivity)
    have hV₂ : r^(K+1)/((K+1).factorial:ℝ)≤v₂ :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hr (sub_le_self _ hz.2.2.1) _) (by positivity)
    have hL₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV₁ (Real.exp_nonneg (p*l))) hc)
      (mul_nonneg hb₀ (Real.exp_nonneg (p*r)))
    have hL₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV₂ (Real.exp_nonneg (p*r))) hc)
      (mul_nonneg (Real.exp_nonneg (p*l)) hb₀)
    have he : Real.exp (p*l)*Real.exp (p*r)≤2*Real.exp (U+V) := by
      rw [←Real.exp_add,←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : l+r≤U+V := by unfold l r; linarith [hz.1,hz.2.2.1]
      nlinarith only [h1,hCorr,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp)]
    refine hPoint.trans ((add_le_add hL₁ hL₂).trans ?_)
    calc
      _ = c*(v₁+v₂)*b₀*(Real.exp (p*l)*Real.exp (p*r)) := by ring
      _ ≤ C := by
        unfold C
        convert (mul_le_mul_of_nonneg_left he (by unfold v₁ v₂; positivity : 0≤c*(v₁+v₂)*b₀)) using 1; ring
  have h := effective_occupied_abs_integral_le μ M f hI hM (fun _=>C)
    (integrable_const _) hBound
  rw [integral_const,show μ.real Set.univ =
    (U^(k+1)/((k+1).factorial:ℝ))*(V^(k+1)/((k+1).factorial:ℝ)) from
      effective_ordered_phase_product_mass (k+1) hU hV,smul_eq_mul] at h
  refine h.trans_eq ?_
  unfold C b₀ c v₁ v₂
  simp only [mul_pow]
  ring

#print axioms effective_mixed_occupied_positive_duplicate_long
end
end JSP960.TrueFourCycle

