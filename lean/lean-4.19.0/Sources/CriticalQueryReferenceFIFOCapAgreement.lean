module

public import CriticalQueryReferenceFIFOProcessedStop
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem reference_fifo_found_mono_time (R : Finset V) (roots : List V) (cap : ℕ)
    (x : Finset V→Bool) (s : RefFIFOState V) :
    Monotone (fun n => ((referenceFIFO R roots cap).run x n s).found) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [show n+1=n+(1:ℕ) by omega,reference_run_add]
  exact (referenceFIFO R roots cap).discovered_mono x _ _

set_option maxHeartbeats 1700000 in
theorem reference_fifo_caps_agree_if_below (R : Finset V) (roots : List V) (cap cap' n : ℕ)
    (x : Finset V→Bool) (s : RefFIFOState V)
    (h : ((referenceFIFO R roots cap).run x n s).found.card<min cap cap') :
    (referenceFIFO R roots cap).run x n s=(referenceFIFO R roots cap').run x n s ∧
      (referenceFIFO R roots cap).readTrace x n s=(referenceFIFO R roots cap').readTrace x n s := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    let F := referenceFIFO R roots cap
    let F' := referenceFIFO R roots cap'
    have hb : s.found.card<min cap cap' := by
      have H := card_le_card (reference_fifo_found_mono_time R roots cap x s (Nat.zero_le (n+1)))
      exact H.trans_lt h
    have hc : ¬s.found.card≥cap := not_le.mpr (hb.trans_le (min_le_left ..))
    have hc' : ¬s.found.card≥cap' := not_le.mpr (hb.trans_le (min_le_right ..))
    have hQuery : F.query s=F'.query s := by simp [F,F',referenceFIFO,refFIFOQuery,hc,hc']
    have hNext : F.next x s=F'.next x s := by
      unfold AnchoredExposure.next
      rw [hQuery]
      change refFIFOUpdate R roots cap s _=refFIFOUpdate R roots cap' s _
      simp only [refFIFOUpdate,hc,hc',ite_false]
    have hTail : (F.run x n (F.next x s)).found.card<min cap cap' := h
    obtain ⟨hRun,hRead⟩ := ih (F.next x s) hTail
    change _=F'.run x (n+1) s ∧ _=F'.readTrace x (n+1) s
    exact ⟨by simpa only [AnchoredExposure.run,←hNext] using hRun,by
      simp only [AnchoredExposure.readTrace,←hNext,←hQuery]
      exact congrArg (fun z => (F.query s).elim z (fun e => (e,x e)::z)) hRead⟩

/-- Successful reference exploration is exactly unchanged by putting
a cap of 2K+1 on the number of vertices discovered.  No queue-width
tail is added: the entire successful prefix is contained in its
closed discovered component union. -/
theorem reference_full_fifo_late_hit_cap_match (R : Finset V) (K : ℕ) (hk : 2*K≤R.card)
    (x : Finset V→Bool) (hHit : ∃ i,K ≤ i ∧ i ≤ 2*K ∧ referenceQueueCount R x i=0) :
    let F := referenceFullFIFO R
    let F' := referenceFIFO R R.toList (2*K+1)
    let stop := referenceProcessedLateEmpty K
    let H := referenceProcessedHorizon R K
    let n := referenceStopAt F stop H x refFIFOStart
    referenceStopAt F' stop H x refFIFOStart=n ∧ n < H ∧
      referenceStoppedTape F' stop H x refFIFOStart=referenceStoppedTape F stop H x refFIFOStart := by
  classical
  dsimp only
  let F := referenceFullFIFO R
  let F' := referenceFIFO R R.toList (2*K+1)
  let stop : ℕ→RefFIFOState V→Prop := referenceProcessedLateEmpty K
  let H := referenceProcessedHorizon R K
  let n := referenceStopAt F stop H x refFIFOStart
  let m := referenceStopAt F' stop H x refFIFOStart
  obtain ⟨hn,hs,hFound⟩ := reference_full_fifo_late_hit_to_microstop R K hk x hHit
  change n < H at hn
  change stop n (F.run x n refFIFOStart) at hs
  have hSub (j : ℕ) (hj : j≤n) :
      ((referenceFIFO R R.toList (R.card+1)).run x j refFIFOStart).found.card<min (R.card+1) (2*K+1) := by
    have hm' := card_le_card (reference_fifo_found_mono_time R R.toList (R.card+1) x refFIFOStart hj)
    change (F.run x n refFIFOStart).found.card≤2*K at hFound
    change ((referenceFIFO R R.toList (R.card+1)).run x j refFIFOStart).found.card≤
      (F.run x n refFIFOStart).found.card at hm'
    have hs' := hm'.trans hFound
    exact lt_min (Nat.lt_succ_of_le (hs'.trans hk)) (Nat.lt_succ_of_le hs')
  have hm : m≤n := by
    apply reference_stopAt_le_of_hit
    have hh := (reference_fifo_caps_agree_if_below R R.toList (R.card+1) (2*K+1) n
      x refFIFOStart (hSub n le_rfl)).1
    change F.run x n refFIFOStart=F'.run x n refFIFOStart at hh
    rwa [←hh]
  have hnm : n≤m := by
    have hmH := hm.trans_lt hn
    have hh := (reference_fifo_caps_agree_if_below R R.toList (R.card+1) (2*K+1) m
      x refFIFOStart (hSub m hm)).1
    change F.run x m refFIFOStart=F'.run x m refFIFOStart at hh
    apply reference_stopAt_le_of_hit
    rw [hh]
    exact (reference_stopAt_spec F' stop H x refFIFOStart).resolve_left hmH.ne
  have he : m=n := hm.antisymm hnm
  have hRead := (reference_fifo_caps_agree_if_below R R.toList (R.card+1) (2*K+1) n
    x refFIFOStart (hSub n le_rfl)).2
  refine ⟨he,hn,?_⟩
  change (m,F'.readTrace x m refFIFOStart)=(n,F.readTrace x n refFIFOStart)
  rw [he]
  exact Prod.ext rfl hRead.symm

end
end JSP960.CriticalQuery.Reference
