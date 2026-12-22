module

public import CriticalQueryReferenceFIFOLateHit
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

def referenceProcessedLateEmpty (K : ℕ) (_ : ℕ) (s : RefFIFOState V) : Prop :=
  K≤s.processed.card ∧ s.queue=[] ∧ s.scan=none

def referenceProcessedHorizon (R : Finset V) (K : ℕ) : ℕ := 2*K*(R.card+2)+1

theorem referenceBatchTime_le (R : Finset V) (x : Finset V→Bool) (i : ℕ) :
    referenceBatchTime R x i ≤ i*(R.card+2) := by
  induction i with
  | zero => simp [referenceBatchTime]
  | succ i ih =>
    rw [referenceBatchTime,Nat.succ_mul]
    have hPre : referencePreRowTime (referenceBatchState R x i)≤1 := by
      unfold referencePreRowTime
      split <;> omega
    change referenceBatchTime R x i + referencePreRowTime (referenceBatchState R x i)+(R.card+1)≤_
    omega

theorem reference_stopAt_le_of_hit (F : AnchoredExposure V (Finset V) (RefFIFOState V))
    (stop : ℕ→RefFIFOState V→Prop) (H i : ℕ) (x : Finset V→Bool) (s : RefFIFOState V)
    (h : stop i (F.run x i s)) : referenceStopAt F stop H x s ≤ i := by
  classical
  apply Nat.find_min'
  exact Or.inr h

theorem reference_fifo_processed_mono_step (R : Finset V) (roots : List V) (cap : ℕ)
    (s : RefFIFOState V) (b : Bool) : s.processed⊆(refFIFOUpdate R roots cap s b).processed := by
  unfold refFIFOUpdate
  split
  · exact Subset.rfl
  · split
    · split <;> exact Subset.rfl
    · exact subset_insert _ _
    · split
      · exact Subset.rfl
      · split <;> exact Subset.rfl

theorem reference_fifo_processed_mono_time (R : Finset V) (roots : List V) (cap : ℕ)
    (x : Finset V→Bool) (s : RefFIFOState V) :
    Monotone (fun n => ((referenceFIFO R roots cap).run x n s).processed) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [show n+1=n+(1:ℕ) by omega,reference_run_add]
  exact reference_fifo_processed_mono_step _ _ _ _ _

theorem reference_fifo_found_le_processed_at_empty (R : Finset V) (roots : List V) (cap n : ℕ)
    (x : Finset V→Bool) :
    let t := (referenceFIFO R roots cap).run x n refFIFOStart
    t.queue=[] → t.scan=none → t.found⊆t.processed := by
  dsimp only
  intro hQ hS v hv
  let t := (referenceFIFO R roots cap).run x n refFIFOStart
  have h := (referenceFIFO_run_inventory R roots cap n x refFIFOStart refFIFO_start_inventory).2.2 v hv
  change v∈t.processed ∨ v∈t.queue ∨ ∃ todo,t.scan=some (v,todo) at h
  rcases h with h|h|⟨_,h⟩
  · exact h
  · rw [hQ] at h; simp at h
  · rw [hS] at h; simp at h

/-- A successful [K,2K] completed-row hit implies genuine unforced
first late empty in microsteps, at a state which has seen at most
2K vertices. This does not use the behavior of the queue after the hit. -/
theorem reference_full_fifo_late_hit_to_microstop (R : Finset V) (K : ℕ) (hk : 2*K≤R.card)
    (x : Finset V→Bool)
    (hHit : ∃ i,K ≤ i ∧ i ≤ 2*K ∧ referenceQueueCount R x i=0) :
    let F := referenceFullFIFO R
    let H := referenceProcessedHorizon R K
    let n := referenceStopAt F (referenceProcessedLateEmpty K) H x refFIFOStart
    let t := F.run x n refFIFOStart
    n < H ∧ referenceProcessedLateEmpty K n t ∧ t.found.card≤2*K := by
  dsimp only
  obtain ⟨i,hiK,hiU,hiz⟩ := hHit
  let m := referenceBatchTime R x i
  let F := referenceFullFIFO R
  let H := referenceProcessedHorizon R K
  let n := referenceStopAt F (referenceProcessedLateEmpty K) H x refFIFOStart
  have ⟨hc,hP⟩ := referenceBatchState_clean_card R x i (hiU.trans hk)
  have hQ : (F.run x m refFIFOStart).queue=[] := List.length_eq_zero_iff.mp hiz
  have hStop : referenceProcessedLateEmpty K m (F.run x m refFIFOStart) :=
    ⟨hP.symm ▸ hiK,hQ,hc.scan⟩
  have hnm : n≤m := reference_stopAt_le_of_hit F (referenceProcessedLateEmpty K) H m x refFIFOStart hStop
  have hm := referenceBatchTime_le R x i
  have hUpper := Nat.mul_le_mul_right (R.card+2) hiU
  have hTime : n < H := by unfold n H referenceProcessedHorizon at *; dsimp only [m] at hnm; omega
  have hE := (reference_stopAt_spec F (referenceProcessedLateEmpty K) H x refFIFOStart).resolve_left hTime.ne
  refine ⟨hTime,hE,?_⟩
  have hSub := reference_fifo_found_le_processed_at_empty R R.toList (R.card+1) n x hE.2.1 hE.2.2
  have hp := reference_fifo_processed_mono_time R R.toList (R.card+1) x refFIFOStart hnm
  have hC := (card_le_card hSub).trans (card_le_card hp)
  exact hC.trans (hP.symm ▸ hiU)

end
end JSP960.CriticalQuery.Reference
