module

public import CriticalQueryActualLateEmptyMask
public import CriticalQueryActualLateDiscardMaskCounts
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def literalOrdinalRankHit (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r : ℕ) (d : V) (h : List (IntegerAction W×OrderedArrival W V))
    (m : Fin (W+3)) (w : Path (Option V) m.val) (e : Fin (W+3)×Fin r) : Prop :=
  ∃ hi : e.1<m,orderedRankHits m.val ⟨e.1.val,hi⟩
    (neighbors G ((chronologicalOrderedBirths h).getD e.2.val d)) w

omit [DecidableEq V] in
theorem actual_literal_row_marker_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r depth radius : ℕ) (d : V) (h : List (IntegerAction W×OrderedArrival W V))
    (m : Fin (W+3)) (w : Path (Option V) m.val) (e : Fin (W+3)×Fin r) :
    e∈actualLateMaskMarkSet G W r depth radius d h (some m) (orderedChildPayload m w) ↔
      e∈lateOrdinalSurplusMask r depth radius (h.map Prod.fst) (some m)∧literalOrdinalRankHit G W r d h m w e := by
  classical
  let E := lateLocalRetainedMask r depth radius (h.map Prod.fst) m
  let code := lateLocalMaskCode m E
  let Y := fun y : Fin r=>(chronologicalOrderedBirths h).getD y.val d
  let S := lateOrdinalSurplusMask r depth radius (h.map Prod.fst) (some m)
  have he : E.map (lateLocalPositionEmbedding m)=S := late_local_mask_maps_to_ordinal_mask _ _ _ _ _
  change e∈physicalOrdinalSurplusReadout G Y m E code (orderedChildPayload m w) ↔ _
  rw [physical_ordinal_surplus_readout_on_birth]
  constructor
  · intro hm
    obtain ⟨z,hz,rfl⟩:=mem_map.mp hm
    have hMem : code z∈S := he ▸ mem_map.mpr ⟨z.val,z.property,rfl⟩
    refine ⟨hMem,⟨z.val.1.isLt,?_⟩⟩
    exact (actual_retained_row_mark_mem G Y m.val E w z).mp hz
  · rintro ⟨hE,hi,ht⟩
    change e∈S at hE
    rw [←he] at hE
    obtain ⟨j,hj,rfl⟩:=mem_map.mp hE
    let z : ↥E := ⟨j,hj⟩
    refine mem_map.mpr ⟨z,(actual_retained_row_mark_mem G Y m.val E w z).mpr ?_,rfl⟩
    exact ht

omit [DecidableEq V] in
theorem actual_literal_row_mask_is_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r depth radius : ℕ) (d : V) (h : List (IntegerAction W×OrderedArrival W V))
    (a : IntegerAction W) (z : OrderedArrival W V) :
    actualLateMaskMarkSet G W r depth radius d h a z=
      (actualLateMaskMarkSet G W r 0 0 d h a z).filter
        (fun e=>e∈lateOrdinalSurplusMask r depth radius (h.map Prod.fst) a) := by
  cases a with
  | none => simp [actualLateMaskMarkSet]
  | some m =>
    rcases z with _|⟨payload|root⟩
    · simp [actualLateMaskMarkSet,physicalOrdinalSurplusReadout]
    · obtain ⟨j,w⟩:=payload
      by_cases he : j=m
      · subst j
        change actualLateMaskMarkSet G W r depth radius d h (some m) (orderedChildPayload m w)=_
        ext e
        rw [mem_filter]
        rw [actual_literal_row_marker_iff]
        have h0 : (some (.inl ⟨m,w⟩) : OrderedArrival W V)=orderedChildPayload m w := rfl
        rw [h0,actual_literal_row_marker_iff]
        have hh := late_ordinal_surplus_mask_nested r depth radius (h.map Prod.fst) (some m)
        tauto
      · simp [actualLateMaskMarkSet,physicalOrdinalSurplusReadout,he]
    · simp [actualLateMaskMarkSet,physicalOrdinalSurplusReadout]

#print axioms actual_literal_row_mask_is_filter
end
end JSP960.CriticalQuery.FixedSample

