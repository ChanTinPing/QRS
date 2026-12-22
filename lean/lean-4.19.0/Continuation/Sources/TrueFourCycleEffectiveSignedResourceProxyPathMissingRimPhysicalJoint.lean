module

public import TrueFourCycleEffectiveSignedResourceProxyPathMissingRimSectors
public import TrueFourCycleEffectiveSignedResourceProxyPathMissingRimPhysical
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

/-- Every positive joint probe covering the full rim path vanishes
on any missing physical link, including both boundary partitions. -/
theorem effective_proxy_missing_rim_physical_joint
    {L : ℕ} (g : Graph) (u : GraphVertex g) {D : ℝ} (hD : D≠0)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (hμ : ∀ᵐ m ∂Measure.pi μ,∀ j,0 ≤ m j) (t s : ℝ)
    (k l : ℕ) (hkl : L≤k+l) (x : Fin (L+1)→effectivePhysicalSpoke g u)
    (hX : ∃ j : Fin L,effectivePhysicalLink g u D (x j.castSucc) (x j.succ)=0) :
    let ν := effectiveLabelPathLifetimes x (fun i=>law i.val) (effectiveProxyFullRimLaw g u law)
    effectiveProxyProbeProbability μ ν k l t s=0 := by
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
  exact (effective_proxy_missing_rim_probe_probabilities (k:=k) (l:=l) μ ν j hν hμj t s).2.2 hkl

#print axioms effective_proxy_missing_rim_physical_joint
end
end JSP960.TrueFourCycle
