module

public import CriticalQueryActualOrdinalBalls
public import CriticalQueryActualGeometricStencil
public import CriticalQueryStencilShapeCounting
@[expose] public section

/-! Every role in a short piece lies inside a geometrically bounded
radius of every other role in that piece, in the literal count forest. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A} {S : Finset (Fin A.known)} {m : ℕ}
local notation "Kept" => (Subtype (fun x : ↥(actualOrdinalHull A S) => x ∈ actualKeptOrdinalHull A hA S m))

def retainedSmaller (x : Kept) : Finset Kept :=
  univ.filter (fun y=>actualKeptOrdinalRank y < actualKeptOrdinalRank x)

theorem retained_smaller_succ (x y : Kept)
    (h : actualKeptOrdinalRank y < actualKeptOrdinalRank x) :
    (retainedSmaller y).card+1≤(retainedSmaller x).card := by
  classical
  have hn : y∉retainedSmaller y := by simp [retainedSmaller]
  rw [←card_insert_of_notMem hn]
  apply card_le_card
  intro z hz
  rcases mem_insert.mp hz with rfl|hz'
  · exact mem_filter.mpr ⟨mem_univ _,h⟩
  · exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hz').2 : actualKeptOrdinalRank z <
      actualKeptOrdinalRank y).trans h⟩

theorem actual_piece_root_of_no_short_parent (x : Kept)
    (h : (certifiedActualKeptSource x).shortVertex=none) : actualPieceRoot x=x := by
  rw [actualPieceRoot,decreasingForestRoot]
  rw [h]

theorem actual_piece_root_reaches (x : Kept) :
    actualKeptOrdinalRank x ∈ ordinalClosedBall A (retainedSmaller x).card
      (actualKeptOrdinalRank (actualPieceRoot x)) := by
  have H : ∀ k (x : Kept),actualKeptOrdinalRank x=k→
      actualKeptOrdinalRank x∈ordinalClosedBall A (retainedSmaller x).card
        (actualKeptOrdinalRank (actualPieceRoot x)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hX
      cases hp : (certifiedActualKeptSource x).shortVertex with
      | none =>
        rw [actual_piece_root_of_no_short_parent x hp]
        exact ordinal_closed_ball_mono A (Nat.zero_le _) _ (mem_singleton_self _)
      | some y =>
        have hL := reduced_stencil_short_vertex_lower (certifiedActualKeptSource x) hp
        have hm := ih (actualKeptOrdinalRank y) (hX ▸ hL) y rfl
        have he : A.parent (actualKeptOrdinalRank x)=some (actualKeptOrdinalRank y) := by
          cases hS : certifiedActualKeptSource x with
          | root hP => rw [hS] at hp; cases hp
          | mixed s p hh => rw [hS] at hp; cases hp
          | short z ht hP =>
            rw [hS] at hp
            change some z=some y at hp
            exact (Option.some.inj hp) ▸ hP
        have hStep : actualKeptOrdinalRank x∈ordinalClosedParentStep A (actualKeptOrdinalRank y) :=
          (ordinal_mem_closed_step_iff _ _ _).mpr (Or.inr (Or.inl ⟨x.val.val.isLt,he⟩))
        rw [actual_piece_root_of_short_parent x y hp]
        exact ordinal_closed_ball_mono A (retained_smaller_succ x y hL) _
          (ordinal_closed_ball_concat A hm (ordinal_closed_ball_one A _ _ hStep))
  exact H (actualKeptOrdinalRank x) x rfl

theorem actual_piece_pair_in_small_ball (x y : Kept) (h : actualPieceRoot x=actualPieceRoot y) :
    actualKeptOrdinalRank y∈ordinalClosedBall A (4*S.card*(m+1)) (actualKeptOrdinalRank x) := by
  have hc (z : Kept) : (retainedSmaller z).card≤2*S.card*(m+1) :=
    (card_le_card (Finset.subset_univ _)).trans (by simpa only [card_univ,Fintype.card_coe] using
      (actual_kept_hull_card (A:=A) (hA:=hA) (S:=S) m))
  have H := ordinal_closed_ball_symm A hA (actualPieceRoot x).val.val.isLt (actual_piece_root_reaches x)
  rw [h] at H
  have hR : (retainedSmaller x).card+(retainedSmaller y).card≤4*S.card*(m+1) := by
    have hh := Nat.add_le_add (hc x) (hc y)
    simpa only [←Nat.add_mul] using hh
  exact ordinal_closed_ball_mono A hR _ (ordinal_closed_ball_concat A H (actual_piece_root_reaches y))

#print axioms actual_piece_pair_in_small_ball
end
end JSP960.CriticalQuery.FixedSample
