module

public import CriticalQueryActualLateAdmissibleStep
public import CriticalQueryActualLateOrderedLocalPosterior
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ordered_actual_ordinal_row (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ)
    (hCap : ∀ x,(hostHits G x T.state.unseen).card≤W+2)
    (hOn : T.state.queue.current≠[] ∨ 0<T.quota)
    (a : IntegerAction W×OrderedArrival W V)
    (ha : 0<(orderedActualStep G W (canonicalArrival T)).mass a) :
    ordinalCountFeasible G T a.1 0 (Fintype.card V:ℝ) ∧
    LiteralLatePhysicalStep G W T.state a.1 a.2 (orderedCanonicalAdvance G W T a.2).state ∧
      (match a.1 with
        | none=>(orderedCanonicalAdvance G W T a.2).quota+1=T.quota
        | some m=>(orderedCanonicalAdvance G W T a.2).quota+m.val=T.quota) := by
  classical
  cases hx : T.state.queue.current with
  | nil =>
    have hp : 0<T.quota := hOn.resolve_left (fun h=>h hx)
    obtain ⟨x,hxU,hxA,hxS,hxQ⟩:=ordered_actual_positive_root_update G T W hx hp a ha
    change (orderedCanonicalAdvance G W T a.2).state=actualRestart T.state x at hxS
    change (orderedCanonicalAdvance G W T a.2).quota=T.quota-1 at hxQ
    rw [hxA] at hxQ
    rw [hxS,hxA]
    exact ⟨by simpa only [ordinalCountFeasible,hx] using hp,.restart x hx hxU,by rw [hxQ]; omega⟩
  | cons x xs =>
    have hA : canonicalArrival T=.pop x T.state.unseen T.quota T.valid := by unfold canonicalArrival; rw [hx]
    rw [hA] at ha
    obtain ⟨m,v,rfl,hd,hm,hL⟩:=ordered_actual_pop_supported_atom G W x T.state.unseen T.quota T.valid (hCap x) a ha
    obtain ⟨hN,hLen,hSub⟩:=ordered_draw_admissible_geometry _ _ _ hd
    have hC : (drawnOrderFinset m.val v).card=m.val := by
      rw [drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hN,hLen]
    have hFit : drawnOrderFinset m.val v⊆hostHits G x T.state.unseen ∧
        (drawnOrderFinset m.val v).card≤T.quota ∧
        T.quota-(drawnOrderFinset m.val v).card≤(T.state.unseen\hostHits G x T.state.unseen).card :=
      ⟨hSub,by rwa [hC],by rwa [hC]⟩
    have hStep := ordered_canonical_update_pop G W T x xs m v hx hFit
    have hFit' : drawnOrderFinset m.val v⊆hostHits G x T.state.unseen ∧
        m.val≤T.quota ∧ T.quota-m.val≤(T.state.unseen\hostHits G x T.state.unseen).card := ⟨hSub,hm,hL⟩
    have hQuota : (orderedCanonicalAdvance G W T (orderedChildPayload m v)).quota=T.quota-m.val := by
      simp only [orderedCanonicalAdvance,orderedChildPayload,hx,dif_pos hFit,hC,dif_pos hFit']
    refine ⟨?_,?_,?_⟩
    · simp only [ordinalCountFeasible,hx]
      exact ⟨hC ▸ card_le_card hSub,hm,hL,by positivity,
        (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (card_le_univ _))⟩
    · change LiteralLatePhysicalStep G W T.state (some m) (orderedChildPayload m v)
        (orderedCanonicalAdvance G W T (orderedChildPayload m v)).state
      rw [hStep]
      exact .pop x xs m v hx hd
    · change (orderedCanonicalAdvance G W T (orderedChildPayload m v)).quota+m.val=T.quota
      omega

#print axioms ordered_actual_ordinal_row
end
end JSP960.CriticalQuery.FixedSample
