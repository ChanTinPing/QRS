module

public import TrueFourCycleIndependentOffNativeMinimalDisjointSwitchReadback
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Once the selected anchor is old at the left endpoint, only the
right-hand incidence needs checking: atlas persistence supplies the
entire interval. Use the actual upper endpoint immediately before
a switch birth to its new anchor. -/
theorem off_native_atlas_old_anchor_interval_lock
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s t e : Edge) (hs₀ : s∈C.graph) (ht₀ : t∈C.graph) (he : e∈C.graph)
    (A B : List (Offer×Edge)) (hA : OffShortAtlasArm C s A t) (hB : OffShortAtlasArm C t B e)
    (x : ℕ) (hx : x≤s.2) (hLast : x∈offExposeEndpoints t)
    (root : Edge) (h0 : C.φ 0=root.1) (h1 : C.φ 1=root.2) :
    ∀ j, (degreeGateResourceAddress C hs s hs₀).length<j →
      j<(degreeGateResourceAddress C hs t ht₀).length →
      ∀ b,(degreeGateOrientedWords root (degreeGateResourceAddress C hs e he))[j]?=some b→b.2=true := by
  obtain ⟨hFirst,hKeep⟩ := off_short_actual_atlas_anchor_persistence C s t A hA x hx hLast
  exact off_native_atlas_actual_interval_lock C hs s t e hs₀ ht₀ he A B hA hB x hFirst hKeep root h0 h1

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
