module

public import CriticalQueryActualOldLossAtPop
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def physicalOldLocalSquare (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W : ℕ) (h : List (IntegerAction W×OrderedArrival W V)) : ℝ :=
  let C := (orderedFineCursor G T W h).state
  match C.queue.current with
  | []=>0
  | x::_=>(TrueChronology.oldHistoryLoss G univ C.processed x:ℝ)^2

def physicalOldSuffixSquare (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ) :
    (n : ℕ)→List (IntegerAction W×OrderedArrival W V)→Path (IntegerAction W×OrderedArrival W V) n→ℝ
  | 0,_,_=>0
  | n+1,h,t=>physicalOldLocalSquare G T W h+physicalOldSuffixSquare G T W n (t.1::h) t.2

def physicalOldOrdinalPrefixSquare (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V) (labels : List V) (p : ℕ) : ℝ :=
  ∑ i∈range p,(ordinalHostOldLoss G labels d i:ℝ)^2

theorem physical_old_local_square_adds_one_ordinal
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W)
    (D loss : ℝ) (hFeas : ordinalCountFeasible G (orderedFineCursor G T W h) a D loss)
    (hAl : physicalCountOrdinalAligned G T W d h)
    (hQ : ordinalQueueSuffix (ordinalFromCounts (h.map Prod.fst)) (ordinalPopCount (h.map Prod.fst)))
    (hP : physicalProcessedOrdinals G T W h)
    (n : ℕ) (w : Path (IntegerAction W×OrderedArrival W V) n) :
    let L := chronologicalOrderedBirths (finalHistory n h w)
    let old := ordinalPopCount (h.map Prod.fst)
    let new := ordinalPopCount (a::(h.map Prod.fst))
    physicalOldLocalSquare G T W h=
      physicalOldOrdinalPrefixSquare G d L new-physicalOldOrdinalPrefixSquare G d L old := by
  dsimp only
  cases hNow : (orderedFineCursor G T W h).state.queue.current <;> cases a
  · simp [physicalOldLocalSquare,hNow,ordinalPopCount]
  · simp only [ordinalCountFeasible,hNow] at hFeas
  · simp only [ordinalCountFeasible,hNow] at hFeas
  · rename_i x xs k
    have he := (actual_supported_pop_old_loss_from_final_labels G T W d h x xs hAl hP hQ hNow n w).2
    simp only [physicalOldLocalSquare,hNow,ordinalPopCount,physicalOldOrdinalPrefixSquare,sum_range_succ,he,
      add_sub_cancel_left]

set_option maxHeartbeats 600000 in
theorem physical_old_suffix_square_prefix_difference
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (a : Path (IntegerAction W) n) (z : Path (OrderedArrival W V) n)
    (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hQ : ordinalQueueSuffix (ordinalFromCounts (h.map Prod.fst)) (ordinalPopCount (h.map Prod.fst)))
    (hP : physicalProcessedOrdinals G T W h)
    (hz : 0<(orderedFixedReferenceCounts G T W n h a).mass z) :
    let tape := zipCountLabels n a z
    let out := finalHistory n h tape
    let L := chronologicalOrderedBirths out
    physicalOldSuffixSquare G T W n h tape=
      physicalOldOrdinalPrefixSquare G d L (ordinalPopCount (out.map Prod.fst))-
        physicalOldOrdinalPrefixSquare G d L (ordinalPopCount (h.map Prod.fst)) := by
  induction n generalizing h with
  | zero => simp [physicalOldSuffixSquare,finalHistory]
  | succ n ih =>
    let C := orderedFineCursor G T W h
    let P := orderedCursorUpdate G W (canonicalArrival C) a.1
    let h' := (a.1,z.1)::h
    let Q := orderedFixedReferenceCounts G T W n h' a.2
    change 0<P.mass z.1*Q.mass z.2 at hz
    have hPos := pos_of_mul_pos_left hz (Q.nonneg z.2)
    have hFeas := pair_replay_ledger_forces_feasible G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0 h a.1 hL hAct.1
      (by omega) Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun x=>Nat.cast_nonneg _) Wh.hostSize
    have hP' := physical_processed_ordinals_positive_step G T W d 0 ((Wh.K*Wh.B+Wh.K:ℕ):ℝ) Wh.r Wh.cap
      h a.1 z.1 hL hQ hP hFeas hPos
    have hL' := (positive_fixed_count_advances_replay_ledger G T W d 0 ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)
      Wh.r Wh.cap h a.1 z.1 hL hAct.1 hFeas hPos).2
    have hQ' : ordinalQueueSuffix (ordinalFromCounts (h'.map Prod.fst)) (ordinalPopCount (h'.map Prod.fst)) := by
      cases he : a.1 with
      | none =>
        simpa only [h',List.map_cons,Prod.fst,he,ordinalFromCounts,ordinalPopCount] using
          actual_ordinal_queue_suffix_step _ _ _ none hQ (he ▸ hAct.1)
      | some k =>
        simpa only [h',List.map_cons,Prod.fst,he,ordinalFromCounts,ordinalPopCount] using
          actual_ordinal_queue_suffix_step _ _ _ (some k) hQ (he ▸ hAct.1)
    let t := zipCountLabels n a.2 z.2
    let out := finalHistory n h' t
    let L := chronologicalOrderedBirths out
    have hSub := ih h' a.2 z.2 hL' (by simp only [h',List.length_cons]; omega) hAct.2 hQ' hP'
      (pos_of_mul_pos_right hz (P.nonneg z.1))
    change physicalOldSuffixSquare G T W n h' t=
      physicalOldOrdinalPrefixSquare G d L (ordinalPopCount (out.map Prod.fst))-
        physicalOldOrdinalPrefixSquare G d L (ordinalPopCount (h'.map Prod.fst)) at hSub
    have hOnce := physical_old_local_square_adds_one_ordinal G T W d h a.1 0 _ hFeas hL.aligned
      hQ hP (n+1) (zipCountLabels (n+1) a z)
    change physicalOldLocalSquare G T W h =
      physicalOldOrdinalPrefixSquare G d L (ordinalPopCount (h'.map Prod.fst))-
        physicalOldOrdinalPrefixSquare G d L (ordinalPopCount (h.map Prod.fst)) at hOnce
    change physicalOldLocalSquare G T W h+physicalOldSuffixSquare G T W n h' t=_
    rw [hSub,hOnce]
    change _=physicalOldOrdinalPrefixSquare G d L (ordinalPopCount (out.map Prod.fst))-
      physicalOldOrdinalPrefixSquare G d L (ordinalPopCount (h.map Prod.fst))
    ring

#print axioms physical_old_suffix_square_prefix_difference
end
end JSP960.CriticalQuery.FixedSample
