module

public import CriticalQueryActualShortPieceBalls
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

def actualOrdinalRosterBall (A : AbstractOrdinalFIFO) (R : ℕ)
    (x : Fin A.known) : Finset (Fin A.known) :=
  univ.filter (fun y=>y.val∈ordinalClosedBall A R x.val)

theorem actual_ordinal_roster_ball_card (A : AbstractOrdinalFIFO) (cap : ℕ)
    (hCap : ordinalCapInvariant A cap) (R : ℕ) (x : Fin A.known) :
    (actualOrdinalRosterBall A R x).card≤(cap+2)^R := by
  let I := actualOrdinalRosterBall A R x
  let f (z : ↥I) : ↥(ordinalClosedBall A R x.val) :=
    ⟨z.val.val,(mem_filter.mp z.property).2⟩
  have hf : Function.Injective f := fun u v he=>Subtype.ext (Fin.ext (congrArg Subtype.val he))
  have hc := Fintype.card_le_of_injective f hf
  simpa only [I,Fintype.card_coe] using hc.trans (by
    simpa only [Fintype.card_coe] using (ordinal_closed_ball_card A cap hCap R x.val))

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def actualStencilMarkSet (A : AbstractOrdinalFIFO) (t : I→Fin A.known) : Finset (Fin A.known) :=
  univ.image t

def actualStencilMarkPiece (A : AbstractOrdinalFIFO) (hA : ordinalInvariant A)
    (m : ℕ) (t : I→Fin A.known) (i : I) :=
  actualPieceRoot (actual_kept_hull_mark (hF:=hA) m
    (marks:=actualStencilMarkSet A t) ⟨t i,mem_image_of_mem _ (mem_univ i)⟩)

omit [DecidableEq I] in
theorem actual_stencil_marks_in_same_piece_ball (A : AbstractOrdinalFIFO) (hA : ordinalInvariant A)
    (m : ℕ) (t : I→Fin A.known) (i j : I)
    (hP : actualStencilMarkPiece A hA m t i=actualStencilMarkPiece A hA m t j) :
    t j∈actualOrdinalRosterBall A (4*Fintype.card I*(m+1)) (t i) := by
  have h0 := actual_piece_pair_in_small_ball _ _ hP
  simp only [actual_kept_hull_mark_read] at h0
  have hM : (actualStencilMarkSet A t).card≤Fintype.card I := by
    simpa only [actualStencilMarkSet,card_univ] using (card_image_le (s:=univ) (f:=t))
  exact mem_filter.mpr ⟨mem_univ _,ordinal_closed_ball_mono A
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hM)) _ h0⟩

/-- Conditional on the real abstract count list, the cost of a
prescribed geometry with h component classes is at most K^h
times a fixed-degree power of the actual maximum batch size. -/
theorem actual_ordinal_stencil_fixed_pattern_count (A : AbstractOrdinalFIFO) (cap : ℕ)
    (hCap : ordinalCapInvariant A cap) (m : ℕ)
    (F : Finset (I→Fin A.known)) (color : I→J) (rep : J→I)
    (hRep : ∀ i,color (rep (color i))=color i)
    (hClass : ∀ t∈F,∀ i j,color i=color j→
      actualStencilMarkPiece A hCap.1 m t i=actualStencilMarkPiece A hCap.1 m t j) :
    F.card≤A.known^Fintype.card J*((cap+2)^(4*Fintype.card I*(m+1)))^Fintype.card I := by
  have H := finite_stencil_size_by_piece_balls F color rep
    (actualOrdinalRosterBall A (4*Fintype.card I*(m+1)))
    ((cap+2)^(4*Fintype.card I*(m+1)))
    (actual_ordinal_roster_ball_card A cap hCap _)
    (fun t ht i=>actual_stencil_marks_in_same_piece_ball A hCap.1 m t (rep (color i)) i
      (hClass t ht _ _ (hRep i)))
  simpa using H

#print axioms actual_ordinal_stencil_fixed_pattern_count
end
end JSP960.CriticalQuery.FixedSample
