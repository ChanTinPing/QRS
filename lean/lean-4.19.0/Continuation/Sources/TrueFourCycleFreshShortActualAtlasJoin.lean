module

public import TrueFourCycleFreshShortActualArmJoin
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The shared formal anchor, physical incoming focuses and common
real terminal (meeting) label belong to the actual atlas; this label is not the fresh tip. No extra abstract
walk relation or independent route is supplied. -/
theorem off_fresh_short_actual_atlas_join
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (G : Graph) (T : Finset Offer) (hTyped : degreeGateTyped S T)
    (hLive : ∀ τ∈T,Eligible G τ) (hPool : ∀ τ,Eligible G τ → τ∈T)
    (e f : Edge) (he : e∈S.graph) (hf : f∈S.graph)
    (k a x y meet : ℕ) (baseL baseR : Offer) :
    let EL := offFreshActualFormalSteps S hs e he
    let ER := offFreshActualFormalSteps S hs f hf
    let FL := offFreshFormalEnd (0,1) (EL.take k)
    let FR := offFreshFormalEnd (0,1) (ER.take k)
    let A := x::((degreeGateOrientedWords (S.φ a,x)
      ((degreeGateResourceAddress S hs e he).drop k)).map Prod.fst)
    let B := y::((degreeGateOrientedWords (S.φ a,y)
      ((degreeGateResourceAddress S hs f hf).drop k)).map Prod.fst)
    offFreshIncidentFormal a FL →
    offFreshIncidentFormal a FR →
    (∀ q∈EL.drop k,offFreshIncidentFormal a q.2) →
    (∀ q∈ER.drop k,offFreshIncidentFormal a q.2) →
    degreeGatePaintEdge S.φ FL=canonicalEdge (S.φ a) x →
    degreeGatePaintEdge S.φ FR=canonicalEdge (S.φ a) y →
    A.getLast?=some meet → B.getLast?=some meet →
    let J := A.dropLast++meet::B.dropLast.reverse
    J.IsChain (offFreshPhysicalLink G (S.φ a)) ∧
      J.head?=some x ∧ J.getLast?=some y := by
  intro EL ER FL FR A B hFL hFR hEL hER hPaintL hPaintR hLastL hLastR J
  have hA : A.IsChain (offFreshPhysicalLink G (S.φ a)) :=
    (off_fresh_actual_exhaust_one_port_suffix S hs G T hTyped hLive hPool e he k a x
      baseL hFL hEL hPaintL).1
  have hB : B.IsChain (offFreshPhysicalLink G (S.φ a)) :=
    (off_fresh_actual_exhaust_one_port_suffix S hs G T hTyped hLive hPool f hf k a y
      baseR hFR hER hPaintR).1
  have hLA : A.dropLast++[meet]=A :=
    List.dropLast_append_getLast? meet (by rw [hLastL]; simp)
  have hLB : B.dropLast++[meet]=B :=
    List.dropLast_append_getLast? meet (by rw [hLastR]; simp)
  have hAL : (A.dropLast++[meet]).IsChain (offFreshPhysicalLink G (S.φ a)) := hLA.symm ▸ hA
  have hBL : (B.dropLast++[meet]).IsChain (offFreshPhysicalLink G (S.φ a)) := hLB.symm ▸ hB
  refine ⟨off_fresh_short_join_real_arms G (S.φ a) meet _ _ hAL hBL, ?_⟩
  apply off_fresh_short_join_end_labels
  · rw [hLA]
    rfl
  · rw [hLB]
    rfl

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
