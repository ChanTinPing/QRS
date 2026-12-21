module

public import CriticalQueryCanonicalScheduleMGF
public import CriticalQueryActualCohortTape
@[expose] public section

/-!
# Deterministic interval indices for the true chronological score MGF
Every such score is the sum over exactly the stated observed time
coordinates, and the exponential variance budget uses length instead
of the full exploration horizon.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {Z : Type*}

def intervalCheck (off len t : ℕ) : Bool := decide (off≤t ∧ t<off+len)

theorem selectedCount_as_interval (check : ℕ→Bool) (n offset : ℕ) :
    selectedCount check n offset=∑ j∈range n,if check (offset+j) then 1 else 0 := by
  induction n generalizing offset with
  | zero => simp [selectedCount]
  | succ n ih =>
    rw [selectedCount,ih,sum_range_succ']
    simp only [Nat.add_zero,Nat.succ_eq_add_one]
    have hh : (∑ t∈range n,if check (offset+1+t) then 1 else 0) =
        ∑ t∈range n,if check (offset+(t+1)) then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      rw [show offset+1+i=offset+(i+1) by omega]
    rw [hh]
    exact add_comm _ _

theorem interval_selected_count (n offset off len : ℕ) :
    selectedCount (intervalCheck off len) n offset ≤ len := by
  rw [selectedCount_as_interval]
  have he : (∑ j∈range n, if intervalCheck off len (offset+j) then 1 else 0) =
      ((range n).filter (fun j=>off≤offset+j ∧ offset+j<off+len)).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro x _
    simp [intervalCheck]
  rw [he]
  have h := card_le_card_of_injOn (fun j : ℕ=>offset+j-off)
    (t := range len)
    (fun j hj=>by
      have hJ := (mem_filter.mp (show j∈(range n).filter (fun j=>off≤offset+j ∧ offset+j<off+len) from hj)).2
      apply mem_range.mpr
      change offset+j-off < len
      omega)
    (fun i hi j hj hh=>by
      have hI := (mem_filter.mp (show i∈(range n).filter (fun j=>off≤offset+j ∧ offset+j<off+len) from hi)).2.1
      have hJ := (mem_filter.mp (show j∈(range n).filter (fun j=>off≤offset+j ∧ offset+j<off+len) from hj)).2.1
      change offset+i-off=offset+j-off at hh
      omega)
  simpa only [card_range] using h

theorem score_as_readOut_sum (d : List Z→Z→ℝ) (check : ℕ→Bool)
    (n offset : ℕ) (hs : List Z) (tr : Path Z n) :
    score d check n offset hs tr =
      ∑ i : Fin n,if check (offset+i.val) then
        d (pathReadAt n hs tr i).1 (pathReadAt n hs tr i).2 else 0 := by
  induction n generalizing offset hs with
  | zero => simp [score]
  | succ n ih =>
    rw [score,Fin.sum_univ_succ,ih]
    simp only [Fin.val_zero,Fin.val_succ,Nat.add_zero,pathReadAt,Fin.cases_zero,Fin.cases_succ]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show offset+1+j.val=offset+(j.val+1) by omega]

#print axioms interval_selected_count
#print axioms score_as_readOut_sum
end
end JSP960.CriticalQuery.Predictable
