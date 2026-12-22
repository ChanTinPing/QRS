module

public import CriticalQueryActualProcessedPartitionStep
public import CriticalQueryPhysicalRawRateVector
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem physical_processed_ordinals_positive_step
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (d : V) (D loss : ℝ) (r cap : ℕ)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W)
    (z : OrderedArrival W V)
    (hL : PairReplayLedger G T W d r cap h)
    (hQ : ordinalQueueSuffix (ordinalFromCounts (h.map Prod.fst)) (ordinalPopCount (h.map Prod.fst)))
    (hP : physicalProcessedOrdinals G T W h)
    (hF : ordinalCountFeasible G (orderedFineCursor G T W h) a D loss)
    (hz : 0<(orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a).mass z) :
    physicalProcessedOrdinals G T W ((a,z)::h) := by
  let C := orderedFineCursor G T W h
  change ordinalCountFeasible G C a D loss at hF
  change 0<(orderedCursorUpdate G W (canonicalArrival C) a).mass z at hz
  cases hS : C.state.queue.current <;> cases a
  · have hp : 0<C.quota := by simpa only [ordinalCountFeasible,hS] using hF
    have hFit : C.state.unseen.Nonempty ∧ 0<C.quota :=
      ⟨card_pos.mp (hp.trans_le C.valid),hp⟩
    simp only [canonicalArrival,hS,dite_eq_left hFit,orderedCursorUpdate] at hz
    obtain ⟨x,he,hX⟩:=positive_mapLaw_has_source _ _ _ hz
    have hx : x∈C.state.unseen := by
      by_contra hn
      change 0<(if x∈C.state.unseen then 1/(C.state.unseen.card:ℝ) else 0) at hX
      simp [hn] at hX
    subst z
    exact physical_processed_ordinals_after_restart G T W d h r cap hL hQ hP x hS hx hp
  · simp only [ordinalCountFeasible,hS] at hF
  · simp only [ordinalCountFeasible,hS] at hF
  · rename_i x xs k
    simp only [ordinalCountFeasible,hS] at hF
    obtain ⟨hFit,hQuota,hPool,_,_⟩:=hF
    have ha : canonicalArrival C=.pop x C.state.unseen C.quota C.valid := by unfold canonicalArrival; rw [hS]
    rw [ha] at hz
    obtain ⟨w,rfl,hw⟩:=positive_fixed_pop_draw_supported G W x C.state.unseen C.quota C.valid k hFit z hz
    obtain ⟨hN,hLen,hSub⟩:=ordered_draw_admissible_geometry _ _ _ hw
    have hm : (drawnOrderFinset k.val w).card=k.val := by
      rw [drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hN,hLen]
    exact physical_processed_ordinals_after_pop G T W d h r cap hL hQ hP x xs k w hS hw
      ⟨hSub,by rwa [hm],by rwa [hm]⟩

theorem supported_count_replay_has_physical_processed_prefix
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
    physicalProcessedOrdinals G T W (finalHistory n h (zipCountLabels n a z)) := by
  induction n generalizing h with
  | zero => exact hP
  | succ n ih =>
    let C := orderedFineCursor G T W h
    let P := orderedCursorUpdate G W (canonicalArrival C) a.1
    let Q := orderedFixedReferenceCounts G T W n ((a.1,z.1)::h) a.2
    change 0<P.mass z.1*Q.mass z.2 at hz
    have hPos := pos_of_mul_pos_left hz (Q.nonneg z.2)
    have hFeas := pair_replay_ledger_forces_feasible G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0 h a.1 hL hAct.1
      (by omega) Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun x=>Nat.cast_nonneg _) Wh.hostSize
    have hP' := physical_processed_ordinals_positive_step G T W d 0 ((Wh.K*Wh.B+Wh.K:ℕ):ℝ) Wh.r Wh.cap
      h a.1 z.1 hL hQ hP hFeas hPos
    have hL' := (positive_fixed_count_advances_replay_ledger G T W d 0 ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)
      Wh.r Wh.cap h a.1 z.1 hL hAct.1 hFeas hPos).2
    have hQ' : ordinalQueueSuffix (ordinalFromCounts (((a.1,z.1)::h).map Prod.fst))
        (ordinalPopCount (((a.1,z.1)::h).map Prod.fst)) := by
      cases he : a.1 with
      | none =>
        simpa only [List.map_cons,Prod.fst,he,ordinalFromCounts,ordinalPopCount] using
          actual_ordinal_queue_suffix_step _ _ _ none hQ (he ▸ hAct.1)
      | some k =>
        simpa only [List.map_cons,Prod.fst,he,ordinalFromCounts,ordinalPopCount] using
          actual_ordinal_queue_suffix_step _ _ _ (some k) hQ (he ▸ hAct.1)
    exact ih ((a.1,z.1)::h) a.2 z.2 hL' (by simp only [List.length_cons]; omega) hAct.2
      hQ' hP' (pos_of_mul_pos_right hz (P.nonneg z.1))

#print axioms supported_count_replay_has_physical_processed_prefix
end
end JSP960.CriticalQuery.FixedSample
