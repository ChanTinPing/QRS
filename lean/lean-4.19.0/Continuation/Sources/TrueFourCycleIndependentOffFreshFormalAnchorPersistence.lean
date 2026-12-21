module

public import TrueFourCycleIndependentOffFreshCanonicalUniqueBirthTop
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def offFreshIncidentFormal (a : ℕ) (e : Edge) : Prop := a=e.1 ∨ a=e.2

def offFreshFormalEnd : Edge→List (Offer×Edge)→Edge
  | e,[]=>e
  | _,(_,g)::rest=>offFreshFormalEnd g rest

def offFreshFormalBirthPath : Edge→List (Offer×Edge)→Prop
  | _,[]=>True
  | e,(t,g)::rest=>degreeGateBirthParent t=e ∧ degreeGateBirthChild t g ∧
      offFreshFormalBirthPath g rest

/-- Above a vertex's birth height, no formal candidate can
reenroll it. If this anchor is present at the end of an outward
branch, it was present at every earlier eligible focus. -/
theorem off_fresh_persist_formal_anchor
    (a : ℕ) (L : List (Offer×Edge)) :
    ∀ e, a≤e.2 → offFreshFormalBirthPath e L →
      offFreshIncidentFormal a (offFreshFormalEnd e L) →
      offFreshIncidentFormal a e ∧ (∀ q∈L,offFreshIncidentFormal a q.2) := by
  induction L with
  | nil => intro e _ _ h; exact ⟨h,by simp⟩
  | cons q L ih =>
    obtain ⟨t,g⟩ := q
    intro e hA hPath hEnd
    obtain ⟨hP,hG,hTail⟩ := hPath
    have hRank : e.2<g.2 := by
      rw [←hP,degree_gate_child_top t g hG]
      exact t.bc
    obtain ⟨hNow,hLater⟩ := ih g (hA.trans hRank.le) hTail hEnd
    have hNow' : a=g.1 := hNow.resolve_right (ne_of_lt (hA.trans_lt hRank))
    refine ⟨?_,?_⟩
    · rw [←hP]
      rcases hG with rfl|rfl
      · exact Or.inl hNow'
      · exact Or.inr hNow'
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact hNow
      · exact hLater q hq

/-- In particular if the two terminal foci share a formal anchor
already born by both chosen fork entrance heights, it is the same
retained anchor in each entire suffix. -/
theorem off_fresh_two_formal_paths_retain_common_anchor
    (a : ℕ) (L R : List (Offer×Edge)) (e f : Edge)
    (hE : a≤e.2) (hF : a≤f.2)
    (hL : offFreshFormalBirthPath e L) (hR : offFreshFormalBirthPath f R)
    (hV : offFreshIncidentFormal a (offFreshFormalEnd e L))
    (hW : offFreshIncidentFormal a (offFreshFormalEnd f R)) :
    (offFreshIncidentFormal a e ∧ ∀ q∈L,offFreshIncidentFormal a q.2) ∧
    (offFreshIncidentFormal a f ∧ ∀ q∈R,offFreshIncidentFormal a q.2) :=
  ⟨off_fresh_persist_formal_anchor a L e hE hL hV,
    off_fresh_persist_formal_anchor a R f hF hR hW⟩

#print axioms off_fresh_persist_formal_anchor
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
