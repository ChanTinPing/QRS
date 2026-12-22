module

public import TrueFourCycleEffectiveSignedResourceProxyPathFunctionalDyson
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set MeasureTheory
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section

/-- Physical rim field of the common private root predictor. Missing
links and the diagonal have value zero in a matrix word, not default
unit survival in the graph. -/
def effectiveProxyRimField (g : Graph) (u : GraphVertex g)
    (P : CutEdge g→ℝ→ℝ) (x y : effectivePhysicalSpoke g u) (t : ℝ) : ℝ :=
  let a := offEndpoint u.1 x.1.1
  let b := offEndpoint u.1 y.1.1
  if h : a≠b ∧ edge a b∈g.toFinset then P ⟨edge a b,h.2⟩ t else 0

theorem effective_proxy_rim_field_continuous (g : Graph) (u : GraphVertex g)
    (P : CutEdge g→ℝ→ℝ) (hP : ∀ e,Continuous (P e))
    (x y : effectivePhysicalSpoke g u) : Continuous (effectiveProxyRimField g u P x y) := by
  unfold effectiveProxyRimField
  dsimp only
  split
  · exact hP _
  · exact continuous_const

theorem effective_proxy_rim_field_phase (g : Graph) (u : GraphVertex g)
    {D : ℝ} (hD : 0<D) (P : CutEdge g→ℝ→ℝ) (θ : CutEdge g→ℝ→ℝ)
    (s : ℝ) (hP : ∀ e,P e (effectiveLinkPhysicalTime D s)=Real.exp (-s)*θ e s)
    (x y : effectivePhysicalSpoke g u) :
    effectiveProxyRimField g u P x y (effectiveLinkPhysicalTime D s)=
      (D*Real.exp (-s))*effectiveNativeRimMatrix g u D θ s x y := by
  by_cases h : offEndpoint u.1 x.1.1≠offEndpoint u.1 y.1.1 ∧
      edge (offEndpoint u.1 x.1.1) (offEndpoint u.1 y.1.1)∈g.toFinset
  · simp only [effectiveProxyRimField,dite_eq_left h,hP,effectiveNativeRimMatrix,
      effectivePhysicalLink,ite_eq_left h,effectivePhysicalRimRatio,dite_eq_left h.2]
    field_simp [hD.ne']
  · simp only [effectiveProxyRimField,dite_eq_right h,effectiveNativeRimMatrix,
      effectivePhysicalLink,ite_eq_right h,zero_mul,mul_zero]

theorem effective_proxy_common_arm_chart
    (g : Graph) (u : GraphVertex g) {D : ℝ} (hD : 0<D)
    (P : CutEdge g→ℝ→ℝ) (hP : ∀ e,Continuous (P e))
    (θ : CutEdge g→ℝ→ℝ) (right : Bool) {a b : ℝ} (hab : a≤b)
    (hPhase : ∀ s∈Icc a b,∀ e,P e (effectiveLinkPhysicalTime D s)=Real.exp (-s)*θ e s) :
    let F := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
      (fun x y=>P y.1 t*effectiveProxyRimField g u P x y t)
    let W := fun s=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
      (effectiveWeightedLink (effectivePhysicalLink g u D)
        (effectivePhysicalArrivalRatio g u θ s) (effectivePhysicalRimRatio g u θ s))
    (∀ k,orderedLinkDyson right (effectiveLinkPhysicalTime D a) F (fun _=>1) k
      (effectiveLinkPhysicalTime D b) = orderedLinkDyson right a W (fun _=>1) k b) ∧
    effectiveOrderedEvolution right (effectiveLinkPhysicalTime D a) F
      (effectiveLinkPhysicalTime D b)=effectiveOrderedEvolution right a W b :=
  effective_proxy_functional_native_dyson_chart g u hD θ (fun x=>P x.1)
    (effectiveProxyRimField g u P) (fun x=>hP x.1)
    (effective_proxy_rim_field_continuous g u P hP) right hab
    (fun s hs x=>hPhase s hs x.1)
    (fun s hs=>effective_proxy_rim_field_phase g u hD P θ s (hPhase s hs))

#print axioms effective_proxy_common_arm_chart
end
end JSP960.TrueFourCycle
