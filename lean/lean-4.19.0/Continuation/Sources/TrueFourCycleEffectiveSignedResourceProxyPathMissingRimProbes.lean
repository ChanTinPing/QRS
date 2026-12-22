module

public import TrueFourCycleEffectiveSignedResourceProxyPathAbsentRimLaw
public import TrueFourCycleEffectiveProbeMarginals
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open scoped Classical BigOperators
noncomputable section

/-- An absent rim has zero weight whenever a probe calls for its
survival. The raw mark need only be nonnegative, even when the other
probe supplies a different deadline at that same rim. -/
theorem effective_proxy_missing_rim_probe_weights
    {L k l : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ)
    (j : Fin L) (hν : ∀ x≥0,offLifetimeTail (ν (.inr j)) x=0)
    (marks : Fin L→ℝ) (hMark : 0 ≤ marks j) (t s : ℝ) :
    (j.val<k → effectiveLeftMarkWeight ν k t marks=0) ∧
    (j.rev.val<l → effectiveRightMarkWeight ν l s marks=0) ∧
    (j.val<k ∨ j.rev.val<l → effectiveJointMarkWeight ν k l t s marks=0) := by
  classical
  have hmL (h : j.val<k) : effectiveLeftDeadline marks k t (.inr j)=some (marks j) :=
    ite_eq_left h
  have hmR (h : j.rev.val<l) : effectiveRightDeadline marks l s (.inr j)=some (marks j) := by
    have hr : L - (j.val + 1) < l := by simpa only [Fin.val_rev] using h
    simp [effectiveRightDeadline, effectivePathLifeRev, effectiveLeftDeadline, hr]
  have hT : effectiveDeadlineTail (ν (.inr j)) (some (marks j))=0 := hν _ hMark
  refine ⟨?_,?_,?_⟩
  · intro hk
    unfold effectiveLeftMarkWeight
    split
    · apply Finset.prod_eq_zero (Finset.mem_univ (.inr j))
      rw [hmL hk]
      exact hT
    · rfl
  · intro hl
    unfold effectiveRightMarkWeight
    split
    · apply Finset.prod_eq_zero (Finset.mem_univ (.inr j))
      rw [hmR hl]
      exact hT
    · rfl
  · intro h
    unfold effectiveJointMarkWeight
    split
    · apply Finset.prod_eq_zero (Finset.mem_univ (.inr j))
      rcases h with hk|hl
      · rw [hmL hk]
        cases hr : effectiveRightDeadline marks l s (.inr j) with
        | none => exact hT
        | some x =>
          exact hν _ (hMark.trans (le_max_left _ _))
      · rw [hmR hl]
        cases hr : effectiveLeftDeadline marks k t (.inr j) with
        | none => exact hT
        | some x =>
          exact hν _ (hMark.trans (le_max_right _ _))
    · rfl

/-- Literal joint and marginal event probabilities, not a bound on
the eventual matrix product. If the ranks cover every rim then the
union of probe reads includes j. -/
theorem effective_proxy_missing_rim_probe_probabilities
    {L k l : ℕ} (μ : Fin L→Measure ℝ) [∀ p,IsProbabilityMeasure (μ p)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ r,IsProbabilityMeasure (ν r)]
    (j : Fin L) (hν : ∀ x≥0,offLifetimeTail (ν (.inr j)) x=0)
    (hμ : ∀ᵐ m ∂Measure.pi μ,0 ≤ m j) (t s : ℝ) :
    let P := (Measure.pi μ).prod (Measure.pi ν)
    (j.val<k → (P (EffectiveLeftProbeEvent k t)).toReal=0) ∧
    (j.rev.val<l → (P (EffectiveRightProbeEvent l s)).toReal=0) ∧
    (L≤k+l → (P (EffectiveJointProbeEvent k l t s)).toReal=0) := by
  intro P
  have H : j.val<k ∨ j.rev.val<l ∨ k+l<L := by
    have hj := j.isLt
    have hr := Fin.val_rev j
    omega
  refine ⟨?_,?_,?_⟩
  · intro hk
    rw [effective_probe_left_probability_integral]
    have hm : (fun m=>effectiveLeftMarkWeight ν k t m)=ᵐ[Measure.pi μ] (fun _=>0) := by
      filter_upwards [hμ] with m hm
      exact (effective_proxy_missing_rim_probe_weights (k := k) (l := l) ν j hν m hm t s).1 hk
    rw [integral_congr_ae hm,integral_zero]
  · intro hl
    rw [effective_probe_right_probability_integral]
    have hm : (fun m=>effectiveRightMarkWeight ν l s m)=ᵐ[Measure.pi μ] (fun _=>0) := by
      filter_upwards [hμ] with m hm
      exact (effective_proxy_missing_rim_probe_weights (k := k) (l := l) ν j hν m hm t s).2.1 hl
    rw [integral_congr_ae hm,integral_zero]
  · intro hkl
    have h' : j.val<k ∨ j.rev.val<l := H.imp id (fun hr=>hr.resolve_right (by omega))
    rw [effective_probe_joint_probability_integral]
    have hm : (fun m=>effectiveJointMarkWeight ν k l t s m)=ᵐ[Measure.pi μ] (fun _=>0) := by
      filter_upwards [hμ] with m hm
      exact (effective_proxy_missing_rim_probe_weights (k := k) (l := l) ν j hν m hm t s).2.2 h'
    rw [integral_congr_ae hm,integral_zero]

#print axioms effective_proxy_missing_rim_probe_probabilities
end
end JSP960.TrueFourCycle
