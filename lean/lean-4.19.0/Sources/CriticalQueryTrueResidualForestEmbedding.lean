module

public import CriticalQueryTrueResidualCommonHole
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V I J : Type*} [DecidableEq V] [Fintype J]

/-- Exact support for the local graph in a shared exterior, when each
of its positions must avoid all collisions and undeclared edges across
the cut. These conditions are the same for a merge and its reverse
split. The graph-internal tests are not folded into this exterior law. -/
theorem true_residual_forest_shared_embedding_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (R P : Finset V)
    (x : I→V) (y : J→V) (hx : Function.Injective x) (hy : Function.Injective y) :
    (∀ a,x a∈residualClosedHole G R (P∪(univ.image y))) ↔
      (∀ a,x a∈residualClosedHole G R P) ∧
        Function.Injective (Sum.elim x y) ∧ (∀ a b,¬G.Adj (x a) (y b)) := by
  classical
  constructor
  · intro H
    have hN (a : I) (b : J) : x a ≠ y b := by
      intro he
      have hs := (mem_residualClosedHole_iff G R _ _).mp (H a)
      exact hs.2.1 (mem_union_right _ (mem_image.mpr ⟨b,mem_univ _,he.symm⟩))
    refine ⟨?_,?_,?_⟩
    · intro a
      apply (mem_residualClosedHole_iff G R P _).mpr
      have h := (mem_residualClosedHole_iff G R _ _).mp (H a)
      exact ⟨h.1,fun hP=>h.2.1 (mem_union_left _ hP),fun k hk=>h.2.2 k (mem_union_left _ hk)⟩
    · intro a b
      cases a <;> cases b
      · exact fun H=>congrArg Sum.inl (hx H)
      · exact fun H=>(hN _ _ H).elim
      · exact fun H=>(hN _ _ H.symm).elim
      · exact fun H=>congrArg Sum.inr (hy H)
    · intro a b
      exact ((mem_residualClosedHole_iff G R _ _).mp (H a)).2.2 _ (mem_union_right _ (mem_image.mpr ⟨b,mem_univ _,rfl⟩))
  · rintro ⟨hP,hI,hAdj⟩ a
    obtain ⟨hR,hPP,hPE⟩ := (mem_residualClosedHole_iff G R P _).mp (hP a)
    apply (mem_residualClosedHole_iff G R _ _).mpr
    refine ⟨hR,?_,?_⟩
    · intro hU
      rcases mem_union.mp hU with h|h
      · exact hPP h
      · obtain ⟨b,_,hb⟩ := mem_image.mp h
        have H : Sum.inl a=(Sum.inr b : Sum I J) := hI hb.symm
        cases H
    · intro z hz
      rcases mem_union.mp hz with h|h
      · exact hPE z h
      · obtain ⟨b,_,rfl⟩ := mem_image.mp h
        exact hAdj a b

end
end JSP960.CriticalQuery.FixedSample
