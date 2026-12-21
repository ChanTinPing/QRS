module

public import TrueFourCycleEffectiveSignedPrefixTwoArmTransposed
public import TrueFourCycleEffectiveSignedPrefixDifference
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped Classical BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]

omit [DecidableEq I] in
theorem effective_occupied_abs_scale_mask (M A : Matrix I I ℝ) (s : ℝ) :
    effectiveOccupiedAbs (fun i j=>s*M i j) A=s*effectiveOccupiedAbs M A := by
  unfold effectiveOccupiedAbs
  simp_rw [mul_assoc,Finset.mul_sum]

set_option maxHeartbeats 4000000 in
/-- Both signed suffixes may be replaced after grouping. The second term uses
transpose symmetry of the *mask* only, not symmetry of the heterogeneous field.
The central factor is held fixed and may depend on both phase variables. -/
theorem effective_occupied_integrated_tail_replacement
    (μ : Measure X) (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j) (hSym : ∀ i j,M i j=M j i)
    (W W₀ : ℝ→EffectiveEucEnd I) (k : ℕ) (S B s : ℝ) (hs : 0≤s)
    (hNative : ∀ (a b : ℝ), 0≤a → a≤b → b≤S →
       ∀ (H : Matrix I I ℝ) (Q : ℝ),0≤Q → (∀ j,columnAbs H j≤Q) →
        s*effectiveOccupiedAbs M ((effectiveSignedLeftTail W k a b-effectiveSignedLeftTail W₀ k a b)*H)≤
          B*((b-a)^(k+1)/((k+1).factorial:ℝ))*Q)
    (a₁ b₁ a₂ b₂ : X→ℝ) (C : X→Matrix I I ℝ) (Q₁ Q₂ : X→ℝ)
    (hPhase : ∀ᵐ x ∂μ,0≤a₁ x ∧ a₁ x≤b₁ x ∧ b₁ x≤S ∧ 0≤a₂ x ∧ a₂ x≤b₂ x ∧ b₂ x≤S)
    (hQ₁ : ∀ᵐ x ∂μ,0≤Q₁ x ∧
      ∀ j,columnAbs (C x*(effectiveSignedLeftTail W k (a₂ x) (b₂ x))ᵀ) j≤Q₁ x)
    (hQ₂ : ∀ᵐ x ∂μ,0≤Q₂ x ∧
      ∀ j,rowAbs (effectiveSignedLeftTail W₀ k (a₁ x) (b₁ x)*C x) j≤Q₂ x)
    (hI₁ : Integrable (fun x=>B*((b₁ x-a₁ x)^(k+1)/((k+1).factorial:ℝ))*Q₁ x) μ)
    (hI₂ : Integrable (fun x=>B*((b₂ x-a₂ x)^(k+1)/((k+1).factorial:ℝ))*Q₂ x) μ)
    (hI : ∀ i j,Integrable (fun x=>
      (effectiveSignedLeftTail W k (a₁ x) (b₁ x)*C x*(effectiveSignedLeftTail W k (a₂ x) (b₂ x))ᵀ -
        effectiveSignedLeftTail W₀ k (a₁ x) (b₁ x)*C x*(effectiveSignedLeftTail W₀ k (a₂ x) (b₂ x))ᵀ) i j) μ) :
    s*effectiveOccupiedAbs M (effectiveEntryIntegral μ (fun x=>
      effectiveSignedLeftTail W k (a₁ x) (b₁ x)*C x*(effectiveSignedLeftTail W k (a₂ x) (b₂ x))ᵀ -
        effectiveSignedLeftTail W₀ k (a₁ x) (b₁ x)*C x*(effectiveSignedLeftTail W₀ k (a₂ x) (b₂ x))ᵀ)) ≤
      (∫ x,B*((b₁ x-a₁ x)^(k+1)/((k+1).factorial:ℝ))*Q₁ x ∂μ)+
      (∫ x,B*((b₂ x-a₂ x)^(k+1)/((k+1).factorial:ℝ))*Q₂ x ∂μ) := by
  rw [←effective_occupied_abs_scale_mask]
  apply effective_occupied_two_arm_outer_tail μ _ (fun i j=>mul_nonneg hs (hM i j))
      _ _ _ _ _ _ _ hI₁ hI₂ hI
  · filter_upwards [hPhase,hQ₁] with x hp hq
    rw [effective_occupied_abs_scale_mask]
    exact hNative (a₁ x) (b₁ x) hp.1 hp.2.1 hp.2.2.1 _ _ hq.1 hq.2
  · filter_upwards [hPhase,hQ₂] with x hp hq
    let H := effectiveSignedLeftTail W₀ k (a₁ x) (b₁ x)*C x
    let L := effectiveSignedLeftTail W k (a₂ x) (b₂ x)
    let L₀ := effectiveSignedLeftTail W₀ k (a₂ x) (b₂ x)
    change effectiveOccupiedAbs (fun i j=>s*M i j) (H*(Lᵀ-L₀ᵀ)) ≤ _
    rw [effective_occupied_abs_scale_mask,←Matrix.transpose_sub,←Matrix.transpose_transpose H,
      ←Matrix.transpose_mul,effective_occupied_abs_transpose _ _ hSym]
    exact hNative (a₂ x) (b₂ x) hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 Hᵀ _ hq.1 hq.2

#print axioms effective_occupied_integrated_tail_replacement
end
end JSP960.TrueFourCycle
