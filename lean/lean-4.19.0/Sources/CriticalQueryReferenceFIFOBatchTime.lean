module

public import CriticalQueryReferenceFIFOBatchState
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

def referenceFullFIFO (R : Finset V) := referenceFIFO R R.toList (R.card+1)

def referenceBatchTime (R : Finset V) (x : Finset V→Bool) : ℕ→ℕ
  | 0 => 0
  | i+1 =>
    let k := referenceBatchTime R x i
    k + referencePreRowTime ((referenceFullFIFO R).run x k refFIFOStart) + (R.card+1)

def referenceBatchState (R : Finset V) (x : Finset V→Bool) (i : ℕ) : RefFIFOState V :=
  (referenceFullFIFO R).run x (referenceBatchTime R x i) refFIFOStart

def referenceReadyTime (R : Finset V) (x : Finset V→Bool) (i : ℕ) : ℕ :=
  referenceBatchTime R x i + referencePreRowTime (referenceBatchState R x i)

def referenceReadyState (R : Finset V) (x : Finset V→Bool) (i : ℕ) : RefFIFOState V :=
  (referenceFullFIFO R).run x (referenceReadyTime R x i) refFIFOStart

theorem referenceReadyState_eq (R : Finset V) (x : Finset V→Bool) (i : ℕ) :
    referenceReadyState R x i=
      (referenceFullFIFO R).run x (referencePreRowTime (referenceBatchState R x i))
        (referenceBatchState R x i) := by
  exact reference_run_add _ _ _ _ _

theorem referenceBatchState_succ (R : Finset V) (x : Finset V→Bool) (i : ℕ) :
    referenceBatchState R x (i+1)=
      (referenceFullFIFO R).run x (R.card+1) (referenceReadyState R x i) := by
  exact reference_run_add _ _ _ _ _

theorem referenceBatchState_clean_card (R : Finset V) (x : Finset V→Bool) (i : ℕ) (hi : i≤R.card) :
    RefFIFOBatchClean R (referenceBatchState R x i) ∧ (referenceBatchState R x i).processed.card=i := by
  induction i with
  | zero => exact ⟨refFIFO_batch_clean_zero R,rfl⟩
  | succ i ih =>
    obtain ⟨hCi,hPi⟩ := ih (by omega)
    have hlt : (referenceBatchState R x i).processed.card<R.card := by rw [hPi]; omega
    have hReady := refFIFO_prep_queue R x (referenceBatchState R x i) hCi hlt
    obtain ⟨hCr,hPr,_,v,Q,hQt⟩ := hReady
    rw [show (referenceFIFO R R.toList (R.card+1)).run x
      (referencePreRowTime (referenceBatchState R x i)) (referenceBatchState R x i) =
        referenceReadyState R x i from (referenceReadyState_eq R x i).symm] at hCr hPr hQt
    have hn := refFIFO_batch_finish_clean R x (referenceReadyState R x i) hCr v Q hQt
    obtain ⟨hCn,hPn,_⟩ := hn
    change ((referenceFullFIFO R).run x (R.card+1) (referenceReadyState R x i)).processed.card=
      (referenceReadyState R x i).processed.card+1 at hPn
    rw [referenceBatchState_succ]
    exact ⟨hCn,by rw [hPn,hPr,hPi]⟩

theorem referenceReadyState_clean (R : Finset V) (x : Finset V→Bool) (i : ℕ) (hi : i<R.card) :
    let t := referenceReadyState R x i
    RefFIFOBatchClean R t ∧ t.processed.card=i ∧
      (t.queue.length:ℝ)=((referenceBatchState R x i).queue.length:ℝ)+
        (if (referenceBatchState R x i).queue=[] then 1 else 0) ∧ ∃ v Q,t.queue=v::Q := by
  obtain ⟨hC,hP⟩ := referenceBatchState_clean_card R x i hi.le
  have hReady := refFIFO_prep_queue R x (referenceBatchState R x i) hC (by simpa only [hP] using hi)
  rw [referenceReadyState_eq]
  exact ⟨hReady.1,hReady.2.1.symm ▸ hP,hReady.2.2⟩

def referenceQueueCount (R : Finset V) (x : Finset V→Bool) (i : ℕ) : ℕ :=
  (referenceBatchState R x i).queue.length

def referencePhysicalBirths (R : Finset V) (x : Finset V→Bool) (i : ℕ) : ℕ :=
  let s := referenceReadyState R x i
  match s.queue with
  | [] => 0
  | v::_ => ((R\s.found).filter (fun u => x {v,u}=true)).card

def referencePhysicalBirthMean (R : Finset V) (x : Finset V→Bool) (q : ℝ) (i : ℕ) : ℝ :=
  q * ((R\(referenceReadyState R x i).found).card:ℝ)

theorem referenceQueueCount_step (R : Finset V) (x : Finset V→Bool) (i : ℕ) (hi : i<R.card) :
    (referenceQueueCount R x (i+1):ℝ)=(referenceQueueCount R x i:ℝ)+
      (referencePhysicalBirths R x i:ℝ)-1+(if referenceQueueCount R x i=0 then 1 else 0) := by
  obtain ⟨hC,_,hN,v,Q,hQt⟩ := referenceReadyState_clean R x i hi
  have hn := refFIFO_batch_finish_clean R x (referenceReadyState R x i) hC v Q hQt
  dsimp only at hn
  obtain ⟨_,_,hQ,hBs,hBd⟩ := hn
  change ((referenceFullFIFO R).run x (R.card+1) (referenceReadyState R x i)).queue=
    Q++referenceRowBirthList x v (referenceReadyState R x i).found (R.erase v).toList at hQ
  have hb : (referenceRowBirthList x v (referenceReadyState R x i).found (R.erase v).toList).length =
      referencePhysicalBirths R x i := by
    rw [←List.toFinset_card_of_nodup hBd,hBs]
    simp [referencePhysicalBirths,hQt]
  rw [referenceQueueCount,referenceBatchState_succ,hQ,List.length_append,hb,Nat.cast_add]
  rw [hQt,List.length_cons,Nat.cast_add,Nat.cast_one] at hN
  have hEq : referenceQueueCount R x i=0 ↔ (referenceBatchState R x i).queue=[] := by
    simp [referenceQueueCount]
  simp only [hEq]
  unfold referenceQueueCount
  linarith

theorem referencePhysicalBirthMean_upper (R : Finset V) (x : Finset V→Bool) (q : ℝ)
    (hq : 0≤q) (i : ℕ) (hi : i<R.card) :
    referencePhysicalBirthMean R x q i≤q*(R.card:ℝ)-q*(i:ℝ) := by
  obtain ⟨hC,hP,_,_⟩ := referenceReadyState_clean R x i hi
  have hsub := card_le_card hC.procSub
  rw [hP] at hsub
  have hsz : (R\(referenceReadyState R x i).found).card≤R.card-i := by
    rw [card_sdiff_of_subset hC.found]
    omega
  have hsz' : ((R\(referenceReadyState R x i).found).card:ℝ)≤(R.card:ℝ)-i := by
    rw [←Nat.cast_sub hi.le]
    exact_mod_cast hsz
  unfold referencePhysicalBirthMean
  rw [←mul_sub]
  exact mul_le_mul_of_nonneg_left hsz' hq

end
end JSP960.CriticalQuery.Reference
