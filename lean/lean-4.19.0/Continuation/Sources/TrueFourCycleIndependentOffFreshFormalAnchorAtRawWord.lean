module

public import TrueFourCycleIndependentOffFreshActualPortCatalogue
public import TrueFourCycleIndependentOffFreshAtlasBirthTopReadout
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Lift an actual catalogued candidate at the already reached
raw address. The equality of words fixes the formal parent by
resource-address injectivity, not by a global paint assumption. -/
theorem off_fresh_native_word_step_keeps_formal_anchor
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (p : Edge) (hp : p∈S.graph) (a y : ℕ) (A : DegreeGateWord) (τ : Offer)
    (ha : a=p.1 ∨ a=p.2)
    (hAddr : degreeGateResourceAddress S hs p hp=A)
    (t : Offer) (ht : t∈S.roster)
    (hToken : degreeGateOfferAddress S hs t ht=(A,τ))
    (hThird : degreeGateThird (degreeGatePaintEdge S.φ p) τ=y)
    (hChild : canonicalEdge (S.φ a) y∈
      degreeGateFirstChildren (degreeGatePaintEdge S.φ p) τ) :
    ∃ hz : (a,t.c)∈S.graph,
      S.φ t.c=y ∧ degreeGateResourceAddress S hs (a,t.c) hz=
        A++[(τ,canonicalEdge (S.φ a) y)] := by
  have hT : S.physical t=τ := congrArg Prod.snd hToken
  have hA : degreeGateResourceAddress S hs (degreeGateBirthParent t) (S.live t ht).1=A :=
    congrArg Prod.fst hToken
  have hP := degree_gate_resource_address_injective S hs (degreeGateBirthParent t) p
    (S.live t ht).1 hp (hA.trans hAddr.symm)
  have hAnchor : a=t.a ∨ a=t.b := by
    rw [←hP] at ha
    exact ha
  have hy : S.φ t.c=y := by
    rw [←off_fresh_atlas_birth_top_readout S t ht,hP,hT]
    exact hThird
  have hLiveChild : canonicalEdge (S.φ a) (S.φ t.c)∈
      degreeGateFirstChildren (degreeGatePaintEdge S.φ p) τ := hy.symm ▸ hChild
  obtain ⟨hz,hzWord⟩ := off_fresh_native_anchored_step_lift S hs t ht (A,τ)
    (degreeGatePaintEdge S.φ p) a hAnchor hA (congrArg (degreeGatePaintEdge S.φ) hP) hT hLiveChild
  refine ⟨hz,hy,?_⟩
  simpa only [hy] using hzWord

#print axioms off_fresh_native_word_step_keeps_formal_anchor
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
