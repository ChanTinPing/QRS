module

public import TrueFourCycleEffectiveSignedPrefixHeadBudget
public import TrueFourCycleEffectiveSignedPrefixTwoArmTransposed
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]
  [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]

set_option maxHeartbeats 1600000 in
theorem effective_occupied_integrated_transposed_compact
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (K : Set X) (hK : IsCompact K)
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j) (hSym : ∀ i j,M i j=M j i)
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) (k : ℕ) (S B : ℝ)
    {A P : ℝ} (hA : 0≤A) (hP0 : 0≤P) (hFn : ∀ t,‖F t‖≤A)
    (hFM : ∀ t,effectiveTwoMarginals (F t) A)
    (hNative : ∀ (right : Bool) (a b : ℝ),0≤a → a≤b → b≤S →
       ∀ (H : Matrix I I ℝ) (Q : ℝ),0≤Q →
        (∀ j,(if right then rowAbs H j else columnAbs H j)≤Q) →
        let U := effectiveArmTotal F right a b-effectiveArmHead F right k a b
        effectiveOccupiedAbs M (if right then H*U else U*H) ≤
          B*((b-a)^k/(k.factorial:ℝ))*Q)
    (a₁ b₁ a₂ b₂ D : X→ℝ) (C : X→Matrix I I ℝ)
    (ha₁ : Continuous a₁) (hb₁ : Continuous b₁) (ha₂ : Continuous a₂) (hb₂ : Continuous b₂)
    (hD : Continuous D) (hC : Continuous C)
    (hPhase : ∀ x∈K,0≤a₁ x ∧ a₁ x≤b₁ x ∧ b₁ x≤S ∧ 0≤a₂ x ∧ a₂ x≤b₂ x ∧ b₂ x≤S)
    (hDC : ∀ x∈K,0≤D x ∧ (∀ j,columnAbs (C x) j≤D x) ∧ ∀ i,rowAbs (C x) i≤D x)
    (hRight : ∀ x∈K,∀ j,columnAbs ((effectiveArmTotal F false (a₂ x) (b₂ x))ᵀ) j≤P) :
    effectiveOccupiedAbs M (effectiveEntryIntegral (μ.restrict K) (fun x=>
      effectiveArmTotal F false (a₁ x) (b₁ x)*C x*(effectiveArmTotal F false (a₂ x) (b₂ x))ᵀ -
        effectiveArmHead F false k (a₁ x) (b₁ x)*C x*(effectiveArmHead F false k (a₂ x) (b₂ x))ᵀ)) ≤
      (∫ x in K,B*((b₁ x-a₁ x)^k/(k.factorial:ℝ))*(D x*P) ∂μ)+
      (∫ x in K,B*((b₂ x-a₂ x)^k/(k.factorial:ℝ))*(effectiveHeadBudget A (a₁ x) (b₁ x) k*D x) ∂μ) := by
  let Q₁ := fun x=>D x*P
  let Q₂ := fun x=>effectiveHeadBudget A (a₁ x) (b₁ x) k*D x
  have hQa : Continuous Q₁ := hD.mul continuous_const
  have hQb : Continuous Q₂ := by
    unfold Q₂ effectiveHeadBudget
    exact (continuous_finset_sum _ (fun l _=>
      ((continuous_const.mul (hb₁.sub ha₁)).pow l).div_const _)).mul hD
  have h1 : Integrable (fun x=>B*((b₁ x-a₁ x)^k/(k.factorial:ℝ))*Q₁ x) (μ.restrict K) :=
    ((continuous_const.mul (((hb₁.sub ha₁).pow k).div_const _)).mul hQa).continuousOn.integrableOn_compact hK
  have h2 : Integrable (fun x=>B*((b₂ x-a₂ x)^k/(k.factorial:ℝ))*Q₂ x) (μ.restrict K) :=
    ((continuous_const.mul (((hb₂.sub ha₂).pow k).div_const _)).mul hQb).continuousOn.integrableOn_compact hK
  have hLeft : Continuous (fun x=>effectiveArmTotal F false (a₁ x) (b₁ x)) :=
    (effective_arm_total_joint_continuous F hF false hA hFn).comp (ha₁.prodMk hb₁)
  have hTranspose : Continuous (fun X : Matrix I I ℝ=>Xᵀ) :=
    continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  have hR : Continuous (fun x=>(effectiveArmTotal F false (a₂ x) (b₂ x))ᵀ) :=
    hTranspose.comp ((effective_arm_total_joint_continuous F hF false hA hFn).comp (ha₂.prodMk hb₂))
  have hS : Continuous (fun x=>effectiveArmHead F false k (a₁ x) (b₁ x)) :=
    (effective_arm_head_joint_continuous F hF false k).comp (ha₁.prodMk hb₁)
  have hT : Continuous (fun x=>(effectiveArmHead F false k (a₂ x) (b₂ x))ᵀ) :=
    hTranspose.comp ((effective_arm_head_joint_continuous F hF false k).comp (ha₂.prodMk hb₂))
  have hWhole := ((hLeft.mul hC).mul hR).sub ((hS.mul hC).mul hT)
  have hInt (i j : I) :
      Integrable (fun x=>
        (effectiveArmTotal F false (a₁ x) (b₁ x)*C x*(effectiveArmTotal F false (a₂ x) (b₂ x))ᵀ -
          effectiveArmHead F false k (a₁ x) (b₁ x)*C x*(effectiveArmHead F false k (a₂ x) (b₂ x))ᵀ) i j)
        (μ.restrict K) :=
    ((continuous_apply j).comp ((continuous_apply i).comp hWhole)).continuousOn.integrableOn_compact hK
  have hKae := ae_restrict_mem (μ:=μ) hK.measurableSet
  refine effective_occupied_integrated_transposed_arms (μ.restrict K) M hM hSym F k S B hNative
    a₁ b₁ a₂ b₂ C Q₁ Q₂ (hKae.mono hPhase) ?_ ?_ h1 h2 hInt
  · filter_upwards [hKae] with x hx
    exact ⟨mul_nonneg (hDC x hx).1 hP0,
      effective_column_budget_matrix_mul _ _ (hDC x hx).1 (hDC x hx).2.1 (hRight x hx)⟩
  · filter_upwards [hKae] with x hx
    have hOrd := (effective_left_head_two_marginals F hF k (hPhase x hx).2.1 hA hFM).1
    exact ⟨mul_nonneg (effective_head_budget_nonneg hA (hPhase x hx).2.1 k) (hDC x hx).1,
      effective_row_budget_matrix_mul _ _ (hDC x hx).1 hOrd (hDC x hx).2.2⟩

#print axioms effective_occupied_integrated_transposed_compact
end
end JSP960.TrueFourCycle

