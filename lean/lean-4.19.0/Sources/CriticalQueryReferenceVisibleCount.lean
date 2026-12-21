module

public import CriticalQueryReferencePhysicalVisibleKernel
public import CriticalQueryVisibleCommonOracle
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section
variable {A J X I : Type*} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]

theorem referenceTranspose_column (m : ℕ) (w : Path (I→X) m) (j : I) (i : Fin m) :
    pathEquiv X m (referenceTranspose m w j) i=(pathEquiv (I→X) m w i) j := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih w.2 i

omit [Fintype J] in
theorem referenceVisibleReport_bucket_exact (bin : A→J) (W m : ℕ)
    (w : Fin m→Option A→Bool) (j : Option J) :
    decodeWindow (referenceVisibleReport bin W m w j) =
      min (W+2) (∑ i,if referenceMarkOutcome bin (w i)=some j then 1 else 0) := by
  unfold referenceVisibleReport referenceMarkedBatch
  rw [decode_countFold]
  simp_rw [referenceTranspose_column,Equiv.apply_symm_apply]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : referenceMarkOutcome bin (w i)=some j
  · simp [referenceOneSite,decodeWindow,hi,Fin.val_one]
  · simp [referenceOneSite,decodeWindow,hi]

theorem referenceVisibleReport_birth_count (bin : A→J) (W m : ℕ)
    (w : Fin m→Option A→Bool) (hW : (∑ i,if w i none then (1:ℕ) else 0)≤W+2) :
    visibleBirthCount (referenceVisibleReport bin W m w) =
      ∑ i,if w i none then (1:ℕ) else 0 := by
  classical
  let f (i : Fin m) (j : Option J) := if referenceMarkOutcome bin (w i)=some j then (1:ℕ) else 0
  have hSum (i : Fin m) : (∑ j,f i j)=(if w i none then (1:ℕ) else 0) := by
    cases hZ : referenceMarkOutcome bin (w i) with
    | none =>
      have hN := (referenceMarkOutcome_none bin (w i)).mp hZ
      simp [f,hN,hZ]
    | some j =>
      have hN : w i none=true := by
        by_contra hn
        exact Option.noConfusion (hZ.symm.trans ((referenceMarkOutcome_none bin (w i)).mpr hn))
      simp [f,hZ,hN,eq_comm]
  have hM : (∑ j,∑ i,f i j)=∑ i,if w i none then (1:ℕ) else 0 := by rw [sum_comm]; exact sum_congr rfl (fun i _ => hSum i)
  unfold visibleBirthCount
  simp_rw [referenceVisibleReport_bucket_exact]
  change (∑ j,min (W+2) (∑ i,f i j))=_
  rw [←hM]
  apply sum_congr rfl
  intro j hj
  apply Nat.min_eq_right
  have hNN : ∑ i,f i j≤∑ j,∑ i,f i j :=
    single_le_sum (fun a _ => Nat.zero_le (∑ i,f i a)) hj
  exact hNN.trans (hM.symm ▸ hW)

end
end JSP960.CriticalQuery.Reference
