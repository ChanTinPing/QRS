module

public import CriticalQueryActualLiteralReferenceSchedule
public import CriticalQueryActualProcessedReplay
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def physicalExactQuota (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W r : ℕ) (h : List (IntegerAction W×OrderedArrival W V)) : Prop :=
  (orderedFineCursor G T W h).quota+(ordinalFromCounts (h.map Prod.fst)).known=r

theorem actual_physical_exact_quota_step
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W r : ℕ)
    (D loss : ℝ) (h : List (IntegerAction W×OrderedArrival W V))
    (a : IntegerAction W) (z : OrderedArrival W V)
    (hOld : physicalExactQuota G T W r h)
    (hF : ordinalCountFeasible G (orderedFineCursor G T W h) a D loss)
    (hz : 0<(orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a).mass z) :
    physicalExactQuota G T W r ((a,z)::h) := by
  let C := orderedFineCursor G T W h
  let A := ordinalFromCounts (h.map Prod.fst)
  change C.quota+A.known=r at hOld
  change ordinalCountFeasible G C a D loss at hF
  change 0<(orderedCursorUpdate G W (canonicalArrival C) a).mass z at hz
  change (orderedCanonicalAdvance G W C z).quota+(ordinalStep A a).known=r
  cases hS : C.state.queue.current <;> cases a
  · have hp : 0<C.quota := by simpa only [ordinalCountFeasible,hS] using hF
    have hFit : C.state.unseen.Nonempty ∧ 0<C.quota := ⟨card_pos.mp (hp.trans_le C.valid),hp⟩
    simp only [canonicalArrival,hS,dite_eq_left hFit,orderedCursorUpdate] at hz
    obtain ⟨x,he,hX⟩:=positive_mapLaw_has_source _ _ _ hz
    have hx : x∈C.state.unseen := by
      by_contra hn
      change 0<(if x∈C.state.unseen then 1/(C.state.unseen.card:ℝ) else 0) at hX
      simp [hn] at hX
    subst z
    have hQuota : C.quota-1≤(C.state.unseen.erase x).card := by
      have h := card_erase_add_one hx
      have hv := C.valid
      omega
    have hFull : x∈C.state.unseen ∧ 0<C.quota ∧ C.quota-1≤(C.state.unseen.erase x).card :=
      ⟨hx,hp,hQuota⟩
    simp only [orderedCanonicalAdvance,hS,eraseOrderArrival,canonicalAdvance,dite_eq_left hFull,ordinalStep]
    omega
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
    have hf : let H := drawnOrderFinset k.val w
        H⊆hostHits G x C.state.unseen ∧ H.card≤C.quota ∧ C.quota-H.card≤(C.state.unseen\hostHits G x C.state.unseen).card :=
      ⟨hSub,by rwa [hm],by rwa [hm]⟩
    have hf' : drawnOrderFinset k.val w⊆hostHits G x C.state.unseen ∧
        k.val≤C.quota ∧ C.quota-k.val≤(C.state.unseen\hostHits G x C.state.unseen).card :=
      ⟨hSub,hQuota,hPool⟩
    simp only [orderedCanonicalAdvance,hS,orderedChildPayload,hm,dite_eq_left hf',ordinalStep]
    omega

theorem actual_physical_exact_quota_matches_reference
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (r cap : ℕ)
    (hL : PairReplayLedger G T W d r cap h) (hQ : physicalExactQuota G T W r h) :
    (literalReferenceRemaining r (h.map Prod.fst))=
      if (orderedFineCursor G T W h).state.queue.current=[] then none else
        some (orderedFineCursor G T W h).quota := by
  apply literal_reference_remaining_matches_actual_quota G T W d h r hL.aligned
  · unfold physicalExactQuota at hQ
    omega
  · exact hL.live.2.2.2.2.2.2.2

#print axioms actual_physical_exact_quota_step
#print axioms actual_physical_exact_quota_matches_reference
end
end JSP960.CriticalQuery.FixedSample
