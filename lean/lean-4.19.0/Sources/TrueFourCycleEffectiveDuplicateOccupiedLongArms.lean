module

public import TrueFourCycleEffectiveDuplicateOrderedSupport
public import TrueFourCycleEffectiveSignedPrefixHeadBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1800000 in
theorem effective_duplicate_long_exterior_integral
    (F : ℝ→EffectiveEucEnd I) (M : Matrix I I ℝ) {K k : ℕ} {S B P U V : ℝ}
    (hCert : EffectiveNativeClosingCertificate F M K S B P) (hSym : ∀ i j,M i j=M j i)
    (hB : 0≤B) (hP : 0≤P) (hU : 0≤U) (hV : 0≤V) (hUS : U≤S) (hVS : V≤S)
    (A W : ℝ→Matrix I I ℝ) {q p : ℝ} (hq : 0≤q) (hp : 0≤p)
    (hA : ∀ t i j,|A t i j|≤q)
    (hWr : ∀ t i,rowAbs (W t) i≤p) (hWc : ∀ t j,columnAbs (W t) j≤p) :
    let μ := (effectiveOrderedPhaseMeasure (k+1) U).prod (effectiveOrderedPhaseMeasure (k+1) V)
    let D := fun z : (Fin (k+1)→ℝ)×(Fin (k+1)→ℝ)=>
      effectiveDuplicatePathProduct A W (k+1) z.1 (fun j=>z.2 j.rev)
    let f := fun z=>
      effectiveArmTotal F false (z.1 0) U * D z * (effectiveArmTotal F false (z.2 0) V)ᵀ -
        effectiveArmHead F false K (z.1 0) U * D z * (effectiveArmHead F false K (z.2 0) V)ᵀ
    (∀ i j,Integrable (fun z=>f z i j) μ) →
    effectiveOccupiedAbs M (effectiveEntryIntegral μ f) ≤
      B*(P*(U^K/(K.factorial:ℝ))+effectiveHeadBudget 2 0 U K*(V^K/(K.factorial:ℝ)))*
        ((q*p*U*V)^(k+1)/((k+1).factorial:ℝ)^2) := by
  intro μ D f hInt
  let X := (Fin (k+1)→ℝ)×(Fin (k+1)→ℝ)
  let L := fun z : X=>effectiveArmTotal F false (z.1 0) U
  let C := fun z : X=>effectiveArmHead F false K (z.1 0) U
  let R := fun z : X=>(effectiveArmTotal F false (z.2 0) V)ᵀ
  let E := fun z : X=>(effectiveArmHead F false K (z.2 0) V)ᵀ
  let Dcap := (q*p)^(k+1)
  let Head := effectiveHeadBudget 2 0 U K
  let v₁ := U^K/(K.factorial:ℝ)
  let v₂ := V^K/(K.factorial:ℝ)
  have hDcap : 0≤Dcap := by unfold Dcap; positivity
  have hHead : 0≤Head := effective_head_budget_nonneg (by norm_num) hU K
  have hDom (z : X) : (∀ i,rowAbs (D z) i≤Dcap) ∧ ∀ j,columnAbs (D z) j≤Dcap :=
    effective_duplicate_path_product_marginals A W hp hq hA hWr hWc (k+1) z.1 (fun j=>z.2 j.rev)
  have hAe : ∀ᵐ z : X ∂μ,0≤z.1 0 ∧ z.1 0≤U ∧ 0≤z.2 0 ∧ z.2 0≤V :=
    effective_duplicate_two_order_support k U V
  let c₁ := B*v₁*(Dcap*P)
  let c₂ := B*v₂*(Head*Dcap)
  have h₁ : ∀ᵐ z ∂μ,effectiveOccupiedAbs M ((L z-C z)*(D z*R z))≤c₁ := by
    filter_upwards [hAe] with z hz
    have hR (j) : columnAbs (R z) j≤P :=
      (hCert.signed_flow false _ V hz.2.2.1 hz.2.2.2 hVS).1 j
    have h1 := hCert.closing false (z.1 0) U hz.1 hz.2.1 hUS (D z*R z) (Dcap*P)
      (mul_nonneg hDcap hP) (effective_column_budget_matrix_mul _ _ hDcap (hDom z).2 hR)
    apply h1.trans
    have hv : (U-z.1 0)^K/(K.factorial:ℝ)≤v₁ := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hz.2.1) (sub_le_self _ hz.1) _) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hB) (mul_nonneg hDcap hP)
  have h₂ : ∀ᵐ z ∂μ,effectiveOccupiedAbs M ((C z*D z)*(R z-E z))≤c₂ := by
    filter_upwards [hAe] with z hz
    let H := C z*D z
    have hHeadC (i) : rowAbs (C z) i≤Head :=
      ((effective_left_head_two_marginals F hCert.continuous_field K hz.2.1
        (by norm_num) hCert.rowcol_cap).1 i).trans
        (effective_head_budget_shorter (by norm_num) (sub_nonneg.mpr hz.2.1) (sub_le_self _ hz.1) K)
    have h2 := hCert.closing false (z.2 0) V hz.2.2.1 hz.2.2.2 hVS Hᵀ (Head*Dcap)
      (mul_nonneg hHead hDcap) (effective_row_budget_matrix_mul _ _ hDcap hHeadC (hDom z).1)
    change effectiveOccupiedAbs M (H * ((effectiveArmTotal F false (z.2 0) V)ᵀ -
      (effectiveArmHead F false K (z.2 0) V)ᵀ)) ≤ _
    rw [←Matrix.transpose_sub,←Matrix.transpose_transpose H,←Matrix.transpose_mul,
        effective_occupied_abs_transpose _ _ hSym]
    apply h2.trans
    have hv : (V-z.2 0)^K/(K.factorial:ℝ)≤v₂ := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hz.2.2.2) (sub_le_self _ hz.2.2.1) _) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hB) (mul_nonneg hHead hDcap)
  have h := effective_occupied_two_arm_outer_tail μ M hCert.mask_nonnegative L C D R E
    (fun _=>c₁) (fun _=>c₂) (integrable_const _) (integrable_const _) hInt h₁ h₂
  rw [integral_const,integral_const,
    show μ.real Set.univ = (U^(k+1)/((k+1).factorial:ℝ))*(V^(k+1)/((k+1).factorial:ℝ)) from
      effective_ordered_phase_product_mass (k+1) hU hV,smul_eq_mul,smul_eq_mul] at h
  refine h.trans_eq ?_
  unfold c₁ c₂ v₁ v₂ Dcap Head
  simp only [mul_pow]
  ring

#print axioms effective_duplicate_long_exterior_integral
end
end JSP960.TrueFourCycle

