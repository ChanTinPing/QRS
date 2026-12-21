module

public import TrueFourCycleIndependentOffShortOriginalMarkedFootprints
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem off_short_original_marked_zero_compatibility
    (N d l r k : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGateNativeMarkedSector N d l r (k+1) G)
    (hSort : ∀ e : CutEdge G,e.val.1≤e.val.2) :
    let T := liveProposals (physicalCompleteOffers N) G
    let J := offNativeSelectedMarkLift N d l r (k+1) G base z hz
    let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
    let F := offShortFormalPairSupport C hs J.t J.u J.ht J.hu
    ∃ (P : OffShortRawParts) (Q : OffShortNativeFootprintData G T),
      P.earlier.length=k ∧ P.leftWord=z.2.1.1 ∧ P.rightWord=z.2.1.2 ∧
      Q.back.length=k ∧ Q.start.1.val=degreeGateWordEnd z.1 P.earlier ∧
      (F.card-(F.image C.φ).card=0 ↔ Q.cleanLocalBack) := by
  intro T J C hs F
  obtain ⟨P,Q,hLen,hW,hV,hFull,hPaint,hBack,hStart⟩ :=
    off_short_original_native_marked_footprints N d l r k G base z hz hSort
  refine ⟨P,Q,hLen,hW,hV,hBack,hStart,?_⟩
  have hZero := off_short_native_data_zero_iff Q
  unfold OffShortNativeFootprintData.fullZero at hZero
  rw [hFull,hPaint] at hZero
  exact hZero

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
