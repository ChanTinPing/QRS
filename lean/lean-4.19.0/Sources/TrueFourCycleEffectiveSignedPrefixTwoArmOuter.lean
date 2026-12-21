module

public import TrueFourCycleEffectiveSignedPrefixNativeBoth
public import TrueFourCycleEffectiveSignedPrefixOuterIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [MeasurableSpace X]

/-- Variable outer phases can have a different centre C and a different
short grouped factor at every point. Only the actual long signed bills
are added; the long-long sector is included once. -/
theorem effective_occupied_two_arm_outer_tail
    (μ : Measure X) (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (L S C R T : X→Matrix I I ℝ) (B₁ B₂ : X→ℝ)
    (hB₁ : Integrable B₁ μ) (hB₂ : Integrable B₂ μ)
    (hInt : ∀ i j,Integrable (fun x=>(L x*C x*R x-S x*C x*T x) i j) μ)
    (h₁ : ∀ᵐ x ∂μ,effectiveOccupiedAbs M ((L x-S x)*(C x*R x))≤B₁ x)
    (h₂ : ∀ᵐ x ∂μ,effectiveOccupiedAbs M ((S x*C x)*(R x-T x))≤B₂ x) :
    effectiveOccupiedAbs M
      (effectiveEntryIntegral μ (fun x=>L x*C x*R x-S x*C x*T x)) ≤
      (∫ x,B₁ x ∂μ)+(∫ x,B₂ x ∂μ) := by
  rw [←MeasureTheory.integral_add hB₁ hB₂]
  refine effective_occupied_abs_integral_le μ M _ hInt hM _ (hB₁.add hB₂) ?_
  filter_upwards [h₁,h₂] with x hx₁ hx₂
  exact (effective_occupied_two_arm_long_split _ _ _ _ _ _ hM).trans
    (add_le_add hx₁ hx₂)

#print axioms effective_occupied_two_arm_outer_tail
end
end JSP960.TrueFourCycle

