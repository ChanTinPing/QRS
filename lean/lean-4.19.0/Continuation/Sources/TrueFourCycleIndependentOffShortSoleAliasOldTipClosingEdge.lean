module

public import TrueFourCycleIndependentOffShortSoleAliasCommonEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- For an old common tip a closing edge is forced if the only
supported neighbours of a freshly finished meeting label come from
the two final births. This conclusion is about the actual edge set;
it does not substitute a private calibrated coefficient. -/
theorem off_short_sole_alias_old_tip_forced_closing_edge
    (x y z zL zR : ℕ) (τ : Offer) (A : Finset Edge)
    (hFace : faceEdges τ = {edge x y,edge x z,edge y z})
    (hN : ∀ w,edge y w∈A→w=x ∨ w=zL ∨ w=zR)
    (hx : z≠x) (hL : z≠zL) (hR : z≠zR) :
    edge y z ∈ faceEdges τ ∧ edge y z∉A := by
  constructor
  · rw [hFace]; simp
  · exact fun h=> (hN z h).elim hx (fun h=>h.elim hL hR)

/-- Source-level bridge for the case where the sole meeting-label
edge on the inherited trunk is the outgoing resource of the common
final birth. A live old tip contributes an extra support edge unless
it spells one of the forbidden actual parent triangles. -/
theorem off_short_sole_alias_old_tip_extra_or_parent
    (x y z a b : ℕ) (τ τL τR : Offer) (A : Finset Edge)
    (hFace : faceEdges τ = {edge x y,edge x z,edge y z})
    (hL : faceEdges τL = {edge x y,edge x a,edge y a})
    (hR : faceEdges τR = {edge x y,edge x b,edge y b})
    (hN : ∀ w,edge y w∈A→w=x ∨ w=a ∨ w=b) (hz : z≠x) :
    edge y z∈faceEdges τ \ A ∨ faceEdges τ=faceEdges τL ∨ faceEdges τ=faceEdges τR := by
  by_cases h : edge y z∈A
  · rcases hN z h with h'|h'|h'
    · exact (hz h').elim
    · exact Or.inr (Or.inl (by rw [hFace,hL,h']))
    · exact Or.inr (Or.inr (by rw [hFace,hR,h']))
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨by rw [hFace]; simp,h⟩)

end
end JSP960.TrueFourCycle
