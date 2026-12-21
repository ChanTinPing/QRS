module

public import TrueFourCycleLongInjectiveActualMiddleBand
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter MeasureTheory Set JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

/-- Exact common residual-depth choice over the finite set of literal
physical subgraphs. The depth schedule is chosen before seeing a rank,
a physical root, or the dial. All retained depths above that schedule
share the same middle tail bound. -/
theorem eventually_longInjective_actual_ordinary_middle_tail {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hSmallV : 5*v<longInjectiveGamma) :
    ∀ᶠ N : ℕ in atTop,∀ grad : ℕ→Graph→Edge→ℝ,
      ∃ q : ℕ→ℕ,∀ (z : PrefixTrace (lowerCommonSteps N)),
      traceGood (fun i G=>G.Sublist (physicalCompleteGraph N) ∧
        t4ActualGood N a i G ∧ sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G ∧
        (∀ e∈G,|grad i G e|≤(N:ℝ))) 0 (physicalCompleteGraph N) z →
      ∀ (d : ℕ→ℕ) (Select : ℕ→Graph→DegreeGateHostMarkedObject→Prop) (K : ℝ),
      |longInjectiveAcceptedMiddleIntegral N z d q K Select grad|≤
        (972*Real.exp 1)*(N:ℝ)^(7-K) := by
  filter_upwards [eventually_longInjective_actual_middle_band ha haε hv hSmallV,
    eventually_ge_atTop (12:ℕ)] with N hBand hn
  intro grad
  let Good (i : ℕ) (G : Graph) : Prop :=
    G.Sublist (physicalCompleteGraph N) ∧ t4ActualGood N a i G ∧
      sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G ∧
      (∀ e∈G,|grad i G e|≤(N:ℝ))
  let A (i : ℕ) : Finset Graph :=
    (physicalCompleteGraph N).sublists.toFinset.filter (Good i)
  have hLocal (i : ℕ) (G : A i) :
      ∃ q,Nonempty (LongInjectiveMiddleBandAt N i q G.val (grad i G.val)) := by
    have H := (mem_filter.mp G.property).2
    exact hBand i G.val H.2.1 H.2.2.1 (grad i G.val) H.2.2.2
  let q0 (i : ℕ) (G : A i) : ℕ := Classical.choose (hLocal i G)
  let q (i : ℕ) : ℕ := Finset.univ.sup (q0 i)
  have hAll (i : ℕ) (G : Graph) (hG : Good i G) :
      Nonempty (LongInjectiveMiddleBandAt N i (q i) G (grad i G)) := by
    have hMem : G∈A i := mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr hG.1),hG⟩
    let g : A i := ⟨G,hMem⟩
    obtain ⟨B⟩ := Classical.choose_spec (hLocal i g)
    exact ⟨longInjective_middle_band_extend B (Finset.le_sup (f:=q0 i) (Finset.mem_univ g))⟩
  refine ⟨q,?_⟩
  intro z hz d Select K
  have HH := traceGood_pointwise_mono hAll (lowerCommonSteps N) 0 (physicalCompleteGraph N) z hz
  exact longInjective_accepted_middle_tail N hn z d q K Select grad HH

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
