module

public import TrueFourCycleEffectiveSignedPrefixTwoArmOrdered
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]

omit [DecidableEq I] in
theorem effective_occupied_abs_transpose (M X : Matrix I I ℝ) (hM : ∀ i j,M i j=M j i) :
    effectiveOccupiedAbs M Xᵀ=effectiveOccupiedAbs M X := by
  unfold effectiveOccupiedAbs
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by
    rw [Matrix.transpose_apply,hM j i]

/-- Outer integrals of the two-armed effective covariance after keeping all
chronological orders beyond one native fixed positive word. Both summands
use the same field and fixed occupied mask. -/
theorem effective_occupied_integrated_transposed_arms
    (μ : Measure X) (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j) (hSym : ∀ i j,M i j=M j i)
    (F : ℝ→EffectiveEucEnd I) (k : ℕ) (S B : ℝ)
    (hNative : ∀ (right : Bool) (a b : ℝ),0≤a → a≤b → b≤S →
       ∀ (H : Matrix I I ℝ) (Q : ℝ),0≤Q →
        (∀ j,(if right then rowAbs H j else columnAbs H j)≤Q) →
        let U := effectiveArmTotal F right a b-effectiveArmHead F right k a b
        effectiveOccupiedAbs M (if right then H*U else U*H) ≤
          B*((b-a)^k/(k.factorial:ℝ))*Q)
    (a₁ b₁ a₂ b₂ : X→ℝ) (C : X→Matrix I I ℝ) (Q₁ Q₂ : X→ℝ)
    (hPhase : ∀ᵐ x ∂μ,0≤a₁ x ∧ a₁ x≤b₁ x ∧ b₁ x≤S ∧ 0≤a₂ x ∧ a₂ x≤b₂ x ∧ b₂ x≤S)
    (hQ₁ : ∀ᵐ x ∂μ,0≤Q₁ x ∧ ∀ j,columnAbs (C x*(effectiveArmTotal F false (a₂ x) (b₂ x))ᵀ) j≤Q₁ x)
    (hQ₂ : ∀ᵐ x ∂μ,0≤Q₂ x ∧ ∀ j,rowAbs (effectiveArmHead F false k (a₁ x) (b₁ x)*C x) j≤Q₂ x)
    (hI₁ : Integrable (fun x=>B*((b₁ x-a₁ x)^k/(k.factorial:ℝ))*Q₁ x) μ)
    (hI₂ : Integrable (fun x=>B*((b₂ x-a₂ x)^k/(k.factorial:ℝ))*Q₂ x) μ)
    (hI : ∀ i j,Integrable (fun x=>
      (effectiveArmTotal F false (a₁ x) (b₁ x)*C x*(effectiveArmTotal F false (a₂ x) (b₂ x))ᵀ -
        effectiveArmHead F false k (a₁ x) (b₁ x)*C x*(effectiveArmHead F false k (a₂ x) (b₂ x))ᵀ) i j) μ) :
    effectiveOccupiedAbs M (effectiveEntryIntegral μ (fun x=>
      effectiveArmTotal F false (a₁ x) (b₁ x)*C x*(effectiveArmTotal F false (a₂ x) (b₂ x))ᵀ -
        effectiveArmHead F false k (a₁ x) (b₁ x)*C x*(effectiveArmHead F false k (a₂ x) (b₂ x))ᵀ)) ≤
      (∫ x,B*((b₁ x-a₁ x)^k/(k.factorial:ℝ))*Q₁ x ∂μ)+
      (∫ x,B*((b₂ x-a₂ x)^k/(k.factorial:ℝ))*Q₂ x ∂μ) := by
  apply effective_occupied_two_arm_outer_tail μ M hM _ _ _ _ _ _ _ hI₁ hI₂ hI
  · filter_upwards [hPhase,hQ₁] with x hp hq
    exact hNative false (a₁ x) (b₁ x) hp.1 hp.2.1 hp.2.2.1 _ _ hq.1 hq.2
  · filter_upwards [hPhase,hQ₂] with x hp hq
    let H := effectiveArmHead F false k (a₁ x) (b₁ x)*C x
    let U := effectiveArmTotal F false (a₂ x) (b₂ x)-effectiveArmHead F false k (a₂ x) (b₂ x)
    change effectiveOccupiedAbs M (H*((effectiveArmTotal F false (a₂ x) (b₂ x))ᵀ -
       (effectiveArmHead F false k (a₂ x) (b₂ x))ᵀ)) ≤ _
    rw [←Matrix.transpose_sub,←Matrix.transpose_transpose H,←Matrix.transpose_mul,
      effective_occupied_abs_transpose _ _ hSym]
    exact hNative false (a₂ x) (b₂ x) hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 Hᵀ _ hq.1 hq.2

#print axioms effective_occupied_integrated_transposed_arms
end
end JSP960.TrueFourCycle

