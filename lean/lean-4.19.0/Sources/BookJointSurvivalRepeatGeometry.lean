module

public import BookJointSurvivalGeometry
public import BookJointSurvivalFirstRead
@[expose] public section

/-!
# Repeated eager type reads versus ordinary births

A raw candidate read alone enrolls no third label. Two distinct physical
focus resources of the same triangle already certify all three labels,
without a claim that either candidate has been invoked. The next lemma
uses the ordinary child-parent omission and retains exceptional cases in
the core, giving the local no-conflict check needed for first-read replay.
-/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival

theorem two_focus_resources_enroll_face {t : Offer} {e f : Edge} {enrolled : Finset ℕ}
    (he : e ∈ faceEdges t) (hf : f ∈ faceEdges t) (hne : e ≠ f)
    (he₁ : e.1 ∈ enrolled) (he₂ : e.2 ∈ enrolled)
    (hf₁ : f.1 ∈ enrolled) (hf₂ : f.2 ∈ enrolled) :
    faceVerts t ⊆ enrolled := by
  simp [Offer.edges] at he hf
  intro x hx
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
    first
    | exact (hne rfl).elim
    | simp only [mem_faceVerts] at hx
      rcases hx with rfl | rfl | rfl <;> assumption

theorem birth_pivot_unique {t : Offer} {e f : Edge} {z : ℕ}
    (hz : z ∈ faceVerts t) (he : e ∈ faceEdges t) (hf : f ∈ faceEdges t)
    (he₁ : e.1 ≠ z) (he₂ : e.2 ≠ z) (hf₁ : f.1 ≠ z) (hf₂ : f.2 ≠ z) :
    e = f := by
  simp [Offer.edges] at he hf
  rcases mem_faceVerts.mp hz with rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
    first
    | rfl
    | exact (he₁ rfl).elim
    | exact (he₂ rfl).elim
    | exact (hf₁ rfl).elim
    | exact (hf₂ rfl).elim

/-- To use the upper first-read comparison the caller must extract the
required checks: a retained ordinary-root/chain side read cannot contain
a registered exceptional face. That global extraction is a *hypothesis*.
All the other possibilities for duplicate physical types are exhausted
here, including merely eager above-threshold reads. -/
theorem retained_scanner_noConflict {O : Type*}
    (E : Enrollment) (enrolled : Finset ℕ) (kind : O → Offer) (focus : O → Edge)
    (trace : List O)
    (hFocus : ∀ o ∈ trace, focus o ∈ faceEdges (kind o))
    (hEndpoint : ∀ o ∈ trace, (focus o).1 ∈ enrolled ∧ (focus o).2 ∈ enrolled)
    (hKnown : ∀ t, faceVerts t ⊆ enrolled → faceEdges t ⊆ E.ordinary ∪ E.extra)
    (hEnabled : ∀ o ∈ trace, enabled E.seed (kind o) = true)
    (hSameFocus : ∀ o ∈ trace, ∀ p ∈ trace, focus o = focus p → kind o = kind p → o = p)
    (hParent : ∀ o ∈ trace, ∀ z ∈ faceVerts (kind o), 0 < E.rank z →
      faceVerts (kind o) = insert z (E.parents z) → (focus o).1 ≠ z ∧ (focus o).2 ≠ z)
    (hExclusion : ∀ o ∈ trace, faceVerts (kind o) ⊆ enrolled →
      (∃ e ∈ faceEdges (kind o), e ∈ E.extra) → ¬E.birthFace (kind o) → False) :
    NoConflict kind trace := by
  intro o ho p hp hKind
  have hP : focus p ∈ faceEdges (kind o) := hKind.symm ▸ hFocus p hp
  by_cases hSame : focus o = focus p
  · exact hSameFocus o ho p hp hSame hKind
  have hAll := two_focus_resources_enroll_face (hFocus o ho) hP hSame
    (hEndpoint o ho).1 (hEndpoint o ho).2 (hEndpoint p hp).1 (hEndpoint p hp).2
  by_cases hB : E.birthFace (kind o)
  · obtain ⟨z,hz,hRank,hSet⟩ := hB
    have ho' := hParent o ho z hz hRank hSet
    have hp' := hParent p hp z (hKind ▸ hz) hRank (hKind ▸ hSet)
    exact (hSame (birth_pivot_unique hz (hFocus o ho) hP ho'.1 ho'.2 hp'.1 hp'.2)).elim
  · have hExtra := exceptional_has_extra ⟨hKnown (kind o) hAll,hEnabled o ho⟩ hB
    exact (hExclusion o ho hAll hExtra hB).elim

end JSP960.BookJointSurvival

