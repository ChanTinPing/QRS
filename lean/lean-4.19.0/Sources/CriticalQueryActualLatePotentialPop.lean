module

public import CriticalQueryActualLiteralSignedDrive
public import CriticalQueryProcessedPoissonEquation
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem weight_distinct_births_as_sum (f : V→ℝ) (L : List V) (h : L.Nodup) :
    FIFO.weight f L=scoreSum f L.toFinset := by
  unfold FIFO.weight scoreSum
  induction L with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩:=List.nodup_cons.mp h
    have hf : x∉xs.toFinset := fun hh=>hx (List.mem_toFinset.mp hh)
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons,sum_insert hf,ih ht]

theorem actual_late_signed_potential_pop
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (x : V) (xs : List V) (hNow : (orderedFineCursor G T W h).state.queue.current=x::xs)
    (k : Fin (W+3)) (z : OrderedArrival W V) (D loss : ℝ)
    (hF : ordinalCountFeasible G (orderedFineCursor G T W h) (some k) D loss)
    (hz : 0<(orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) (some k)).mass z)
    (Q : FiniteLaw (IntegerAction W)) (p : ℝ) (f : V→ℝ) (s : ℕ) :
    let U := orderedFineCursor G T W h
    let T' := orderedCanonicalAdvance G W U z
    let g := finitePotential G p f s
    let B := hostHits G x U.state.unseen
    let I := liftedCenteredPhysicalScore G W g (canonicalArrival U) Q (eraseOrderArrival z)
    let bias := (liftedPrescribedCountMean Q/(B.card:ℝ))*scoreSum g B-hostStep G p g x
    queueWeight g T'.state-queueWeight g U.state=
      I+bias-f x+(hostStep G p)^[s] f x := by
  let U := orderedFineCursor G T W h
  let g := finitePotential G p f s
  let B := hostHits G x U.state.unseen
  change U.state.queue.current=x::xs at hNow
  change ordinalCountFeasible G U (some k) D loss at hF
  change 0<(orderedCursorUpdate G W (canonicalArrival U) (some k)).mass z at hz
  have hA : canonicalArrival U=.pop x U.state.unseen U.quota U.valid := by unfold canonicalArrival; rw [hNow]
  rw [hA] at hz
  simp only [ordinalCountFeasible,hNow] at hF
  obtain ⟨hFit,hQuota,hLeft,_,_⟩ := hF
  obtain ⟨w,rfl,hw⟩:=positive_fixed_pop_draw_supported G W x U.state.unseen U.quota U.valid k hFit z hz
  let born := drawnOrderList k.val w
  obtain ⟨hN,hLen,hSub⟩:=ordered_draw_admissible_geometry _ _ _ hw
  have hm : (drawnOrderFinset k.val w).card=k.val := by
    rw [drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hN,hLen]
  have hF' : let H := drawnOrderFinset k.val w
      H⊆B ∧ H.card≤U.quota ∧ U.quota-H.card≤(U.state.unseen\B).card :=
    ⟨hSub,by rwa [hm],by rwa [hm]⟩
  have hState := ordered_canonical_update_pop G W U x xs k w hNow hF'
  have hT := queueWeight_potential_pop G p f s U.state x xs born hNow
  dsimp only
  change queueWeight g (orderedCanonicalAdvance G W U (orderedChildPayload k w)).state-queueWeight g U.state=_
  rw [hState]
  have hErase : retainedPayload (eraseOrderArrival (orderedChildPayload k w))=born.toFinset := by
    simpa only [eraseOrderArrival,orderedChildPayload,retainedPayload,born] using drawnOrderFinset_eq_list k.val w
  change queueWeight g (actualPop G U.state x born)-queueWeight g U.state=
    liftedCenteredPhysicalScore G W g (canonicalArrival U) Q (eraseOrderArrival (orderedChildPayload k w))+
      ((liftedPrescribedCountMean Q/(B.card:ℝ))*scoreSum g B-hostStep G p g x)-f x+
        (hostStep G p)^[s] f x
  rw [hA,liftedCenteredPhysicalScore,hErase,←weight_distinct_births_as_sum _ _ hN]
  simp only [B]
  exact hT.trans (by ring)

#print axioms actual_late_signed_potential_pop
end
end JSP960.CriticalQuery.FixedSample
