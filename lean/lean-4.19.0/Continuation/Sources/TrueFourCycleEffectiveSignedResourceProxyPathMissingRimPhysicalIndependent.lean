module

public import TrueFourCycleEffectiveSignedResourceProxyPathMissingRimSectors
public import TrueFourCycleEffectiveSignedResourceProxyPathMissingRimPhysical
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

/-- The independent overlap still covers all rims with its TWO
original marginal probes taken together. Missing links remain exact
zeros before unrestricted physical words are priced. -/
theorem effective_proxy_missing_rim_physical_independent
    {L : ℕ} (g : Graph) (u : GraphVertex g) {D : ℝ} (hD : D≠0)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (hμ : ∀ᵐ m ∂Measure.pi μ,∀ j,0 ≤ m j) (t s : ℝ)
    (x : Fin (L+1)→effectivePhysicalSpoke g u)
    (hX : ∃ j : Fin L,effectivePhysicalLink g u D (x j.castSucc) (x j.succ)=0) :
    let ν := effectiveLabelPathLifetimes x (fun i=>law i.val) (effectiveProxyFullRimLaw g u law)
    effectiveProxyIndepOverlapBill μ ν t s=0 := by
  classical
  intro ν
  obtain ⟨j,hm⟩ := hX
  let A := offEndpoint u.val (x j.castSucc).val.val
  let B := offEndpoint u.val (x j.succ).val.val
  have hAB : ¬(A≠B ∧ edge A B∈g.toFinset) := by
    intro hab
    have hz : effectivePhysicalLink g u D (x j.castSucc) (x j.succ)=D⁻¹ :=
      ite_eq_left hab
    exact inv_ne_zero hD (hz.symm.trans hm)
  have hν : ∀ z≥0,offLifetimeTail (ν (.inr j)) z=0 := by
    intro z hz
    change offLifetimeTail (if h : A≠B ∧ edge A B∈g.toFinset
      then law ⟨edge A B,h.2⟩ else effectiveProxyAbsentRimLaw) z=0
    rw [dite_eq_right hAB]
    exact effective_proxy_absent_rim_law_zero hz
  have hμj : ∀ᵐ m ∂Measure.pi μ,0 ≤ m j := by
    filter_upwards [hμ] with m hm
    exact hm j
  unfold effectiveProxyIndepOverlapBill
  dsimp only
  apply sum_eq_zero
  intro k _
  apply sum_eq_zero
  intro l _
  by_cases h : L+1≤k.val+l.val
  · rw [ite_eq_left h]
    have H := effective_proxy_missing_rim_probe_probabilities (k:=k.val) (l:=l.val)
      μ ν j hν hμj t s
    by_cases hJ : j.val<k.val
    · rw [H.1 hJ,zero_mul]
    · have hr := Fin.val_rev j
      have hj := j.isLt
      rw [H.2.1 (by omega),mul_zero]
  · rw [ite_eq_right h]

#print axioms effective_proxy_missing_rim_physical_independent
end
end JSP960.TrueFourCycle
