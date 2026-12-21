module

public import SATNullFiniteRows
@[expose] public section

/-! Compact integer harmonic rows. Grouping the large exponents reduces the
arithmetic replay to fifteen weights per row. -/

namespace Response.SATSign
open Finset

def nullGroup (t : ℕ) : ℕ :=
  if t<11 then t else if t<16 then 11 else if t<24 then 16 else if t<32 then 24 else 32

def nullGroupEnd (a : ℕ) : ℕ :=
  if a<11 then a+1 else if a=11 then 16 else if a=16 then 24 else if a=24 then 32 else 1200

def nullGroupStarts : Finset ℕ := insert 32 (insert 24 (insert 16 (range 12)))

def nullGroups (N : ℕ) : Finset ℕ := nullGroupStarts.filter (· < N-1)

private theorem groupStart_iff {a : ℕ} :
    a ∈ nullGroupStarts ↔ a<11 ∨ a=11 ∨ a=16 ∨ a=24 ∨ a=32 := by
  simp only [nullGroupStarts, mem_insert, mem_range]
  omega

theorem nullGroup_mem {N t : ℕ} (ht : t∈range (N-1)) :
    nullGroup t∈nullGroups N := by
  rw [nullGroups, mem_filter, groupStart_iff]
  have ht' := mem_range.mp ht
  unfold nullGroup
  split_ifs <;> omega

theorem nullGroup_fiber {N a : ℕ} (hN : N≤1200) (ha : a∈nullGroups N) :
    ((range (N-1)).filter fun t => nullGroup t=a) = Ico a (min (N-1) (nullGroupEnd a)) := by
  have hA := groupStart_iff.mp (mem_filter.mp ha).1
  ext t
  simp only [mem_filter, mem_range, mem_Ico, lt_min_iff]
  unfold nullGroup nullGroupEnd
  split_ifs <;> omega

theorem nullGroup_lower {a : ℕ} (ha : a∈nullGroupStarts) :
    a < nullGroupEnd a := by
  have h := groupStart_iff.mp ha
  unfold nullGroupEnd
  split_ifs <;> omega

theorem nullGroup_representative {N t : ℕ} (ht : t∈range (N-1)) :
    nullGroup t≤t ∧ (nullGroup t=t ∨ 11≤nullGroup t) := by
  have ht' := mem_range.mp ht
  unfold nullGroup
  split_ifs <;> omega

private def nullNumber (x : ℕ) : ℤ := (x:ℤ)*((x:ℤ)-1)*((x:ℤ)+1)

def nullGroupCoeff (N a : ℕ) : ℤ :=
  nullNumber (N-a)-nullNumber (N-nullGroupEnd a)

def nullGroupedBill (N : ℕ) : ℤ :=
  ∑ a∈nullGroups N, nullGroupCoeff N a*nullRatioUnits N a

def nullGroupedRowOK (N : ℕ) : Bool :=
  decide ((∀ a∈nullGroups N, nullFiniteWeight N a<nullL3Units N) ∧
    nullL2Units N≤nullL3Units N ∧ nullGroupedBill N<0)

theorem nullGroupedRow_sound {N : ℕ} (h : nullGroupedRowOK N=true) :
    (∀ a∈nullGroups N, nullFiniteWeight N a<nullL3Units N) ∧
      nullL2Units N≤nullL3Units N ∧ nullGroupedBill N<0 :=
  of_decide_eq_true h

private theorem nullNumber_diff (N t : ℕ) :
    (nullNumber (N-t):ℝ)-(nullNumber (N-(t+1)):ℝ) =
      3*((N-t:ℕ):ℝ)*((N-t-1:ℕ):ℝ) := by
  rw [← Nat.sub_sub]
  generalize N-t=x
  cases x with
  | zero => norm_num [nullNumber]
  | succ x =>
    unfold nullNumber
    push_cast
    ring

theorem nullGroupCoeff_sum {N a : ℕ} (hN : 1≤N) (ha : a∈nullGroups N) :
    (nullGroupCoeff N a:ℝ) =
      ∑ t∈Ico a (min (N-1) (nullGroupEnd a)), 3*((N-t:ℕ):ℝ)*((N-t-1:ℕ):ℝ) := by
  have hA : a≤min (N-1) (nullGroupEnd a) :=
    le_min (mem_filter.mp ha).2.le (nullGroup_lower (mem_filter.mp ha).1).le
  have hTel (k : ℕ) : (∑ t∈range k, ((nullNumber (N-t):ℝ)-(nullNumber (N-(t+1)):ℝ))) =
      (nullNumber N:ℝ)-(nullNumber (N-k):ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      ring
  simp_rw [← nullNumber_diff]
  rw [sum_Ico_eq_sub _ hA, hTel, hTel]
  unfold nullGroupCoeff
  push_cast
  by_cases h : nullGroupEnd a≤N-1
  · rw [min_eq_right h]
    ring
  · rw [min_eq_left (by omega), show N-(N-1)=1 by omega]
    have hNum : N-nullGroupEnd a=0 ∨ N-nullGroupEnd a=1 := by omega
    rcases hNum with hNum | hNum <;> rw [hNum] <;> norm_num [nullNumber]

end Response.SATSign
