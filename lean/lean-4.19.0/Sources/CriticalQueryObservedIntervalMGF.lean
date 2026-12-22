module

public import CriticalQueryScheduleIntervals
public import CriticalQueryActualIntervalDrive
@[expose] public section

/-!
# The uniform real MGF controls exactly the observed scalar intervals
The actual score is a finite observation-path function. Every checked
window can be chosen after observing the archive, because the bound
has already taken a finite union over deterministic positions.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample FIFO
noncomputable section
variable {Z : Type*}

def innovationOnPath (d : List Z→Z→ℝ) (n : ℕ) (hs : List Z) (tr : Path Z n) (i : ℕ) : ℝ :=
  if hi : i<n then d (pathReadAt n hs tr ⟨i,hi⟩).1 (pathReadAt n hs tr ⟨i,hi⟩).2 else 0

theorem observed_score_is_interval (d : List Z→Z→ℝ) (n off len : ℕ)
    (hL : off+len≤n) (hs : List Z) (tr : Path Z n) :
    score d (intervalCheck off len) n 0 hs tr =
      intervalScalar (innovationOnPath d n hs tr) off len := by
  rw [score_as_readOut_sum]
  simp only [Nat.zero_add,intervalCheck,decide_eq_true_eq,←sum_filter,intervalScalar]
  let D := (univ : Finset (Fin n)).filter (fun i=>off ≤ i.val ∧ i.val < off+len)
  change (∑ i∈D,d (pathReadAt n hs tr i).1 (pathReadAt n hs tr i).2) =
    ∑ j∈range len,innovationOnPath d n hs tr (off+j)
  apply sum_bij (fun i _=>i.val-off)
  · intro i hi
    obtain ⟨h0,h1⟩ := (mem_filter.mp hi).2
    exact mem_range.mpr (by omega)
  · intro i hi j hj h
    have h0 := (mem_filter.mp hi).2.1
    have h1 := (mem_filter.mp hj).2.1
    apply Fin.ext
    change i.val-off=j.val-off at h
    omega
  · intro j hj
    have hj' := mem_range.mp hj
    have he : off+j<n := by omega
    refine ⟨⟨off+j,he⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · change off ≤ off+j ∧ off+j < off+len
      exact ⟨by omega,by omega⟩
    · change off+j-off=j
      omega
  · intro i hi
    have h0 := (mem_filter.mp hi).2.1
    have hEq : off+(i.val-off)=i.val := by omega
    change d (pathReadAt n hs tr i).1 (pathReadAt n hs tr i).2 =
      innovationOnPath d n hs tr (off+(i.val-off))
    rw [hEq]
    simp only [innovationOnPath,dite_eq_left i.isLt]
 
end
end JSP960.CriticalQuery.Predictable

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

theorem simultaneous_actual_chronological_intervals
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : I→V→ℝ)
    (schedule : List (Arrival (V:=V))→ArrivalAction V)
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good] (off len : I→ℕ)
    (b v R L : ℝ) (hb : 0<b) (hv : 0<v) (hR : 0<R) (hL : 0≤L) (hLR : L≤v*R)
    (n : ℕ) (hs : List (Arrival (V:=V))) (hWin : ∀ i,(len i:ℝ)≤R)
    (hN : ∀ i,off i+len i≤n)
    (hf : ∀ i x,|f i x|≤b) (hA : ∀ hist,good hist→BatchScoreCap G v (schedule hist)) :
    eventMass (pathLaw (fun h=>arrivalLaw G (schedule h)) hs n)
      (fun tr=>∃ i,intervalThreshold b v R L≤
        intervalScalar (innovationOnPath (predictableScore G (f i) schedule good) n hs tr)
          (off i) (len i))≤(Fintype.card I:ℝ)*Real.exp (-L) := by
  let check := fun i : I=>intervalCheck (off i) (len i)
  have hCnt (i : I) : ((selectedCount (check i) n 0):ℝ)≤R :=
    ((Nat.cast_le (α:=ℝ)).2 (interval_selected_count n 0 (off i) (len i))).trans (hWin i)
  have h := simultaneous_true_schedule_scores G f schedule good check b v R L hb hv hR hL hLR
    n 0 hs hCnt hf hA
  have he (i : I) (tr : Path (Arrival (V:=V)) n) :
      score (predictableScore G (f i) schedule good) (check i) n 0 hs tr =
        intervalScalar (innovationOnPath (predictableScore G (f i) schedule good) n hs tr)
          (off i) (len i) := observed_score_is_interval _ _ _ _ (hN i) _ _
  simpa only [he] using h

#print axioms simultaneous_actual_chronological_intervals
end
end JSP960.CriticalQuery.FixedSample
