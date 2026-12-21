module

public import CriticalQueryActualCohortIntervals
public import CriticalQueryTruePopDiffusion
@[expose] public section

/-!
# Bounded chronological score windows drive any actual cohort prefix
The absolute drift is charged only for that many real pop positions.
The signed martingale scores are still summed before taking absolute
values, on the exact same observed interval.
-/
namespace JSP960.CriticalQuery.FIFO
open Finset
noncomputable section
variable {V : Type*}

def intervalScalar (innovation : ℕ→ℝ) (offset length : ℕ) : ℝ :=
  ∑ j∈range length,innovation (offset+j)

theorem intervalScalar_cons (innovation : ℕ→ℝ) (offset length : ℕ) :
    intervalScalar innovation offset (length+1) =
      innovation offset+intervalScalar innovation (offset+1) length := by
  unfold intervalScalar
  rw [sum_range_succ']
  simp only [Nat.add_zero,Nat.succ_eq_add_one]
  have h : (∑ j∈range length,innovation (offset+(j+1))) =
       ∑ j∈range length,innovation (offset+1+j) :=
    sum_congr rfl fun j _=>congrArg innovation (by omega)
  rw [h]
  exact add_comm _ _

theorem interval_drive_minus_innovation (g gNext : V→ℝ)
    (tape : List (Option (V×List V))) (innovation : ℕ→ℝ) (d : ℝ)
    (hStep : ∀ i pair,tape[i]?=some (some pair) →
      |(weight g pair.2-gNext pair.1)-innovation i|≤d)
    (done : CohortBatches V) (before after : List (Option (V×List V)))
    (hT : tape=before++done.map some++after) :
    |(weight g (childList done)-weight gNext (parentList done)) -
      intervalScalar innovation before.length done.length|≤(done.length:ℝ)*d := by
  induction done generalizing before with
  | nil => simp [intervalScalar,childList,parentList,weight]
  | cons pair done ih =>
    have hEq : tape[before.length]?=some (some pair) := by
      rw [hT]
      simp only [List.map_cons,List.append_assoc]
      rw [List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    have h0 := hStep before.length pair hEq
    have hT' : tape=(before++[some pair])++done.map some++after := by
      rw [hT]
      simp [List.append_assoc]
    have h1 := ih _ hT'
    have he : (before++[some pair]).length=before.length+1 := by simp
    rw [he] at h1
    have hc : childList (pair::done)=pair.2++childList done := rfl
    have hp : parentList (pair::done)=pair.1::parentList done := rfl
    rw [hc,hp,weight_append,List.length_cons,intervalScalar_cons]
    have hW : weight gNext (pair.1::parentList done)=gNext pair.1+weight gNext (parentList done) := rfl
    rw [hW]
    have hE : weight g pair.2+weight g (childList done) -
       (gNext pair.1+weight gNext (parentList done)) -
       (innovation before.length+intervalScalar innovation (before.length+1) done.length) =
       ((weight g pair.2-gNext pair.1)-innovation before.length)+
         ((weight g (childList done)-weight gNext (parentList done))-
           intervalScalar innovation (before.length+1) done.length) := by ring
    rw [hE]
    exact (abs_add_le _ _).trans ((add_le_add h0 h1).trans_eq (by push_cast; ring))

theorem true_interval_signed_drive (g gNext : V→ℝ)
    (tape : List (Option (V×List V))) (innovation : ℕ→ℝ) (d E W : ℝ) (hd : 0≤d)
    (hStep : ∀ i pair,tape[i]?=some (some pair) →
      |(weight g pair.2-gNext pair.1)-innovation i|≤d)
    (hStat : ∀ (offset length : ℕ), (length:ℝ)≤W → offset+length≤tape.length →
      |intervalScalar innovation offset length|≤E)
    (done : CohortBatches V) (before after : List (Option (V×List V)))
    (hLen : (done.length:ℝ)≤W) (hT : tape=before++done.map some++after) :
    |weight g (childList done)-weight gNext (parentList done)|≤E+W*d := by
  have hInt : before.length+done.length≤tape.length := by
    rw [hT,List.length_append,List.length_append,List.length_map]
    omega
  have hD := interval_drive_minus_innovation g gNext tape innovation d hStep done before after hT
  have hM := hStat before.length done.length hLen hInt
  have hh := abs_sub_le (weight g (childList done)-weight gNext (parentList done))
    (intervalScalar innovation before.length done.length) 0
  simp only [sub_zero] at hh
  have hh' := add_le_add (hD.trans (mul_le_mul_of_nonneg_right hLen hd)) hM
  exact hh.trans (hh'.trans_eq (add_comm ..))

#print axioms true_interval_signed_drive
end
end JSP960.CriticalQuery.FIFO
