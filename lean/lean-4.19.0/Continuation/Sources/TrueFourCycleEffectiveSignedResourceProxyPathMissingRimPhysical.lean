module

public import TrueFourCycleEffectiveSignedResourceProxyPathMissingRimCovariance
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

/-- Literal unconditioned endpoint-word common score equals the sum
with every rim occupied. Thus removal of missing-link words costs
exactly zero, separately from non-simple and non-induced errors. -/
theorem effective_proxy_missing_rim_physical_sum
    {L : ℕ} (g : Graph) (u : GraphVertex g) {D : ℝ} (hD : D≠0)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (hμ : ∀ᵐ m ∂Measure.pi μ,∀ j,0 ≤ m j) (t s : ℝ)
    (a b : effectivePhysicalSpoke g u) :
    let I := effectivePhysicalSpoke g u
    let P := {p : Fin (L+1)→I // p 0=a ∧ p (Fin.last L)=b}
    let f (p : P) := effectiveProxyPathCovariance μ
      (effectiveLabelPathLifetimes p.val (fun i=>law i.val) (effectiveProxyFullRimLaw g u law)) t s
    (∑ p : P,f p) =
      ∑ p∈(univ : Finset P).filter (fun p=>∀ j : Fin L,
        effectivePhysicalLink g u D (p.val j.castSucc) (p.val j.succ)≠0),f p := by
  classical
  intro I P f
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  split
  · rfl
  · rename_i hh
    obtain ⟨j,hj⟩ := not_forall.mp hh
    have hm : effectivePhysicalLink g u D (p.val j.castSucc) (p.val j.succ)=0 :=
      not_ne_iff.mp hj
    let A := offEndpoint u.val (p.val j.castSucc).val.val
    let B := offEndpoint u.val (p.val j.succ).val.val
    have hAB : ¬(A≠B ∧ edge A B∈g.toFinset) := by
      intro hab
      have hz : effectivePhysicalLink g u D (p.val j.castSucc) (p.val j.succ)=D⁻¹ :=
        ite_eq_left hab
      exact inv_ne_zero hD (hz.symm.trans hm)
    unfold f
    apply effective_proxy_missing_rim_covariance_zero μ _ j
    · intro z hz
      change offLifetimeTail (effectiveProxyFullRimLaw g u law
        (p.val j.castSucc) (p.val j.succ)) z=0
      change offLifetimeTail (if h : A≠B ∧ edge A B∈g.toFinset
        then law ⟨edge A B,h.2⟩ else effectiveProxyAbsentRimLaw) z=0
      rw [dite_eq_right hAB]
      exact effective_proxy_absent_rim_law_zero hz
    · filter_upwards [hμ] with m hm
      exact hm j

#print axioms effective_proxy_missing_rim_physical_sum
end
end JSP960.TrueFourCycle
