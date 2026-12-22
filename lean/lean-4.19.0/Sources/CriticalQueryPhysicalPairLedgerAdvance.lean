module

public import CriticalQueryPhysicalPairReplayLedger
@[expose] public section

/-! Every positive label atom propagates the numerical replay ledger;
hence uniform feasibility is inherited all the way down a frozen good
count script, with no need to discard exceptional host-label paths. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem positive_fixed_count_advances_replay_ledger
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (d : V) (D loss : ℝ) (r cap : ℕ)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W)
    (z : OrderedArrival W V)
    (hL : PairReplayLedger G T W d r cap h)
    (hAction : ordinalCountActionGood (ordinalFromCounts (h.map Prod.fst)) cap a)
    (hF : ordinalCountFeasible G (orderedFineCursor G T W h) a D loss)
    (hz : 0<(orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a).mass z) :
    PairOrdinalPhysicalRow G T W d D loss h a z ∧
      PairReplayLedger G T W d r cap ((a,z)::h) := by
  let C := orderedFineCursor G T W h
  have hAl := positive_fixed_count_row_certificate G T W d D loss h a z hL.aligned hF hz
  refine ⟨hAl.1,?_⟩
  change ordinalCountFeasible G C a D loss at hF
  change 0<(orderedCursorUpdate G W (canonicalArrival C) a).mass z at hz
  have hState (z : OrderedArrival W V) (a : IntegerAction W) :
      orderedFineCursor G T W ((a,z)::h)=orderedCanonicalAdvance G W C z := rfl
  cases hQ : C.state.queue.current <;> cases a
  · have hp : 0<C.quota := by simpa only [ordinalCountFeasible,hQ] using hF
    have hU : C.state.unseen.Nonempty := card_pos.mp (hp.trans_le C.valid)
    have hA : C.state.unseen.Nonempty ∧ 0<C.quota := ⟨hU,hp⟩
    simp only [canonicalArrival,hQ,dite_eq_left hA,orderedCursorUpdate] at hz
    obtain ⟨x,he,hX⟩:=positive_mapLaw_has_source _ _ _ hz
    have hx : x∈C.state.unseen := by
      by_contra hm
      change 0<(if x∈C.state.unseen then 1/(C.state.unseen.card:ℝ) else 0) at hX
      rw [ite_eq_right hm] at hX
      exact (lt_irrefl _) hX
    subst z
    have hFit : C.quota-1≤(C.state.unseen.erase x).card := by
      have hh := card_erase_add_one hx
      have ht := C.valid
      omega
    have hB : x∈C.state.unseen ∧ 0<C.quota ∧ C.quota-1≤(C.state.unseen.erase x).card := ⟨hx,hp,hFit⟩
    have hNext : orderedFineCursor G T W ((none,some (.inr x))::h)=
        ⟨actualRestart C.state x,C.quota-1,hFit⟩ := by
      rw [hState]
      simp only [orderedCanonicalAdvance,hQ,eraseOrderArrival,canonicalAdvance,dite_eq_left hB]
    have hLive := physical_live_invariant_after_supported_root G C.state univ x hx hQ hL.unseen hL.live
    refine ⟨hAl.2,?_,?_,?_,?_,?_,?_⟩
    · dsimp only; rw [hNext]; exact hLive
    · dsimp only
      rw [hNext]
      change C.state.unseen.erase x=actualUnseen G univ C.state.processed (insert x C.state.roots)
      rw [hL.unseen,unseen_after_forced_root]
    · rw [hNext]
      exact hL.proc.trans (Nat.le_succ _)
    · rw [hNext]
      exact (card_insert_le x C.state.roots).trans (Nat.succ_le_succ hL.roots)
    · rw [hNext]
      exact (Nat.sub_le _ _).trans hL.quotaUpper
    · rw [hNext,List.length_cons,Nat.succ_mul]
      have hh := hL.quotaLower
      change r≤C.quota+h.length*(cap+1) at hh
      change r≤C.quota-1+(h.length*(cap+1)+(cap+1))
      omega
  · simp only [ordinalCountFeasible,hQ] at hF
  · simp only [ordinalCountFeasible,hQ] at hF
  · rename_i x xs m
    have hCap : m.val≤cap := hAction.2
    simp only [ordinalCountFeasible,hQ] at hF
    obtain ⟨hFit,hQuota,hPool,hRoom,hLoss⟩:=hF
    have hAct : canonicalArrival C=.pop x C.state.unseen C.quota C.valid := by unfold canonicalArrival; rw [hQ]
    rw [hAct] at hz
    obtain ⟨w,rfl,hw⟩:=positive_fixed_pop_draw_supported G W x C.state.unseen C.quota C.valid
      m hFit z hz
    obtain ⟨hN,hLen,hSub⟩:=ordered_draw_admissible_geometry _ _ _ hw
    have hm' : (drawnOrderFinset m.val w).card=m.val := by
      rw [drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hN,hLen]
    have hf : let H := drawnOrderFinset m.val w
         H⊆hostHits G x C.state.unseen ∧ H.card≤C.quota ∧
          C.quota-H.card≤(C.state.unseen\hostHits G x C.state.unseen).card := by
      dsimp only
      rw [hm']
      exact ⟨hSub,hQuota,hPool⟩
    have hNext : orderedFineCursor G T W ((some m,orderedChildPayload m w)::h)=
        ⟨actualPop G C.state x (drawnOrderList m.val w),C.quota-m.val,hPool⟩ := by
      rw [hState]
      dsimp only at hf
      simp only [orderedCanonicalAdvance,hQ,orderedChildPayload,dite_eq_left hf]
      congr 1
      rw [hm']
    have hLive := physical_live_invariant_after_supported_pop G C.state univ x xs (drawnOrderList m.val w)
      hQ hN (by simpa only [←drawnOrderFinset_eq_list] using hSub) hL.unseen hL.live
    refine ⟨hAl.2,?_,?_,?_,?_,?_,?_⟩
    · dsimp only; rw [hNext]; exact hLive
    · dsimp only
      rw [hNext]
      change C.state.unseen\hostHits G x C.state.unseen =
        actualUnseen G univ (insert x C.state.processed) C.state.roots
      rw [hL.unseen,unseen_after_full_batch]
    · rw [hNext]
      exact (card_insert_le x C.state.processed).trans (Nat.succ_le_succ hL.proc)
    · rw [hNext]
      exact hL.roots.trans (Nat.le_succ _)
    · rw [hNext]
      exact (Nat.sub_le _ _).trans hL.quotaUpper
    · rw [hNext,List.length_cons,Nat.succ_mul]
      have hh := hL.quotaLower
      change r≤C.quota+h.length*(cap+1) at hh
      change r≤C.quota-m.val+(h.length*(cap+1)+(cap+1))
      omega

#print axioms positive_fixed_count_advances_replay_ledger
end
end JSP960.CriticalQuery.FixedSample
