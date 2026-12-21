module

public import TrueFourCycleIndependentOffFreshActualVisitEnrolledLift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.RemovalTerminalLaw
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem off_fresh_canonical_edge_equal_cases (a b x y : ℕ)
    (h : canonicalEdge a b=canonicalEdge x y) :
    (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  simp only [canonicalEdge,Prod.mk.injEq] at h
  omega

/-- The sole label collision gives exactly two possible sorted
formal resources painting the anchor/tip rim. Membership in the
enrolled set is required for both endpoints. -/
theorem off_fresh_sole_pair_rim_fibre
    (φ : ℕ→ℕ) (U : Set ℕ) (a b c : ℕ)
    (hPair : OffFreshSolePair φ U b c) (ha : a∈U) (hab : a≠b) (hac : a≠c)
    (r : Edge) (h₁ : r.1∈U) (h₂ : r.2∈U)
    (hSort : r.1≤r.2)
    (hRim : degreeGatePaintEdge φ r=canonicalEdge (φ a) (φ b)) :
    r=canonicalEdge a b ∨ r=canonicalEdge a c := by
  have hA (x : ℕ) (hx : x∈U) (he : φ x=φ a) : x=a := by
    rcases hPair.2.2.2.2 x hx a ha he with he|⟨_,he⟩|⟨_,he⟩
    · exact he
    · exact (hac he).elim
    · exact (hab he).elim
  have hB (x : ℕ) (hx : x∈U) (he : φ x=φ b) : x=b ∨ x=c := by
    rcases hPair.2.2.2.2 x hx b hPair.1 he with he|⟨he,_⟩|⟨he,_⟩
    · exact Or.inl he
    · exact Or.inl he
    · exact Or.inr he
  have hs : r=canonicalEdge r.1 r.2 := by
    unfold canonicalEdge
    rw [min_eq_left hSort,max_eq_right hSort]
  rcases off_fresh_canonical_edge_equal_cases (φ r.1) (φ r.2) (φ a) (φ b)
    (show canonicalEdge (φ r.1) (φ r.2)=_ from hRim) with h|h
  · have hX := hA _ h₁ h.1
    rcases hB _ h₂ h.2 with hY|hY
    · exact Or.inl (hs.trans (by rw [hX,hY]))
    · exact Or.inr (hs.trans (by rw [hX,hY]))
  · have hY := hA _ h₂ h.2
    rcases hB _ h₁ h.1 with hX|hX
    · exact Or.inl (hs.trans (by rw [hX,hY]; simp [canonicalEdge,min_comm,max_comm]))
    · exact Or.inr (hs.trans (by rw [hX,hY]; simp [canonicalEdge,min_comm,max_comm]))

#print axioms off_fresh_sole_pair_rim_fibre
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
