module

public import CriticalQueryActualKeptRouteCert
public import Mathlib.Data.Finset.Card
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

variable {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A} {S : Finset (Fin A.known)}

def actualShortSegmentSet (m : ℕ) (tip : ↥(actualOrdinalHull A S)) :
    Finset ↥(actualOrdinalHull A S) := by
  classical
  by_cases h : ∃ seg : ActualHullSegment (hA:=hA) tip,seg.ordinalList.length≤m
  · exact (tip::(Classical.choose h).tail).toFinset
  · exact ∅

theorem actual_short_segment_set_card (m : ℕ) (tip : ↥(actualOrdinalHull A S)) :
    (actualShortSegmentSet (hA:=hA) m tip).card≤m := by
  classical
  unfold actualShortSegmentSet
  split
  · rename_i h
    exact (List.toFinset_card_le _).trans (by simpa only [ActualHullSegment.ordinalList,List.length_map] using
      (Classical.choose_spec h))
  · simp

theorem actual_short_segment_set_contains {m : ℕ} {tip : ↥(actualOrdinalHull A S)}
    (seg : ActualHullSegment (hA:=hA) tip) (hs : seg.ordinalList.length≤m)
    (x : ↥(actualOrdinalHull A S)) (hx : x∈tip::seg.tail) :
    x∈actualShortSegmentSet (hA:=hA) m tip := by
  classical
  unfold actualShortSegmentSet
  split
  · rename_i h
    rw [List.mem_toFinset,←seg.tail_eq (Classical.choose h)]
    exact hx
  · rename_i h
    exact (h ⟨seg,hs⟩).elim

theorem actual_kept_hull_card (m : ℕ) :
    (actualKeptOrdinalHull A hA S m).card≤2*S.card*(m+1) := by
  classical
  let Q := actualOrdinalHullSpecial A hA S
  let U := Q.biUnion (actualShortSegmentSet (hA:=hA) m)
  have hSub : actualKeptOrdinalHull A hA S m ⊆ Q∪U := by
    intro x hx
    rcases (mem_filter.mp hx).2 with hx|⟨tip,seg,hS,hX⟩
    · exact mem_union_left _ hx
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨tip,seg.tipSpecial,actual_short_segment_set_contains seg hS x hX⟩)
  have hU : U.card≤Q.card*m :=
    card_biUnion_le_card_mul _ _ _ (fun tip _=>actual_short_segment_set_card m tip)
  calc
    _ ≤ (Q∪U).card := card_le_card hSub
    _ ≤ Q.card+U.card := card_union_le _ _
    _ ≤ Q.card*(m+1) := by rw [mul_add,mul_one]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (actual_ordinal_hull_special_card A hA S)

#print axioms actual_kept_hull_card
end
end JSP960.CriticalQuery.FixedSample
