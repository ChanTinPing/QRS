module

public import TrueFourCycleEffectiveSignedResourceProxyPathCommonArm
public import TrueFourCycleEffectiveSignedResourceProxyPathJointCentrePositive
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section

/-- The same two Jacobians rebase the positive joint center with its
deficit removed. Both actual rim factors remain present. -/
theorem effective_proxy_common_positive_centre_chart
    (g : Graph) (u : GraphVertex g) {D : ℝ} (hD : 0<D)
    (P : CutEdge g→ℝ→ℝ) (θ : CutEdge g→ℝ→ℝ) (a b : ℝ)
    (hPhase : ∀ s∈({a,b}:Set ℝ),∀ e,
      P e (effectiveLinkPhysicalTime D s)=Real.exp (-s)*θ e s) :
    let A := fun s=>effectiveLinkPhysicalTime D s
    let R : ℝ → Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ := fun t : ℝ=>
      (fun x y=>effectiveProxyRimField g u P x y t :
        Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
    (effectiveLinkPhaseRate D a*effectiveLinkPhaseRate D b) •
      (R (A a)*diagonal (fun j : effectivePhysicalSpoke g u=>P j.1 (max (A a) (A b))) * (R (A b))ᵀ) =
    effectiveProxyJointSpokeCentre (effectiveNativeRimMatrix g u D θ)
      (fun y s=>Real.exp (-s)*θ y.1 s) (a,b) := by
  intro A R
  have ht : Monotone A := effective_link_physical_time_mono hD
  have hRa : R (A a)=(D*Real.exp (-a)) • effectiveNativeRimMatrix g u D θ a := by
    ext x y
    exact effective_proxy_rim_field_phase g u hD P θ a (hPhase a (by simp)) x y
  have hRb : R (A b)=(D*Real.exp (-b)) • effectiveNativeRimMatrix g u D θ b := by
    ext x y
    exact effective_proxy_rim_field_phase g u hD P θ b (hPhase b (by simp)) x y
  have hMax : max a b∈({a,b}:Set ℝ) := by
    rcases le_total a b with h|h <;> simp [h]
  rw [hRa,hRb,effective_spoke_two_jacobians hD.ne']
  unfold effectiveProxyJointSpokeCentre
  have hTail (s : ℝ) (hs : s ∈ ({a,b}:Set ℝ)) (j : effectivePhysicalSpoke g u) :
      P j.1 (A s) = Real.exp (-s)*θ j.1 s := hPhase s hs j.1
  simp_rw [←ht.map_max,hTail _ hMax]

#print axioms effective_proxy_common_positive_centre_chart
end
end JSP960.TrueFourCycle
