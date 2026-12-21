module

public import TrueFourCycleIndependentOffRealSignedStep
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

inductive OffSecondSector
  | nested | injectiveDisjoint | injectiveShort | injectiveLong
  | sharedDirty | disjointDirty
  | disjointOne | disjointTwo | returnOld | returnShort | returnLong
  deriving DecidableEq, Fintype

/-- Formal sharing and actual equality are different bits. The repeat
count refers to positive births before any terminal gate-tip choice. -/
def offSecondSector (nested shared equal tipOld : Bool) (copies m cutoff : ℕ) :
    OffSecondSector :=
  if nested then .nested else
  if copies=0 then
    if !shared then .injectiveDisjoint else
    if m<cutoff then .injectiveShort else .injectiveLong
  else
  if !shared then
    if !equal && decide (copies=1) then .disjointOne else
    if equal && decide (copies=2) then .disjointTwo else .disjointDirty
  else
    if !equal || decide (copies≠1) then .sharedDirty else
    if tipOld then .returnOld else
      if m<cutoff then .returnShort else .returnLong

theorem off_first_return_short_iff (u v w z : Bool) (r m k : ℕ) :
    offSecondSector u v w z r m k = .returnShort ↔
      u=false ∧ v=true ∧ w=true ∧ r=1 ∧ z=false ∧ m<k := by
  cases u <;> cases v <;> cases w <;> cases z <;>
    by_cases h0 : r=0 <;> by_cases h1 : r=1 <;> by_cases h2 : r=2 <;>
    by_cases hk : m<k <;> simp_all [offSecondSector]
  all_goals split <;> simp

theorem off_first_return_long_iff (u v w z : Bool) (r m k : ℕ) :
    offSecondSector u v w z r m k = .returnLong ↔
      u=false ∧ v=true ∧ w=true ∧ r=1 ∧ z=false ∧ k≤m := by
  cases u <;> cases v <;> cases w <;> cases z <;>
    by_cases h0 : r=0 <;> by_cases h1 : r=1 <;> by_cases h2 : r=2 <;>
    by_cases hk : m<k <;> simp_all [offSecondSector, Nat.not_lt]
  all_goals split <;> simp

/-- Exact no-loss partition: classify actual ordered marked occurrences
once, retaining their signed coefficient in the selected summand. -/
theorem off_second_sector_partition {X : Type*} (A : Finset X)
    (s : X → OffSecondSector) (coeff : X → ℝ) :
    (∑ x∈A, coeff x) = ∑ j : OffSecondSector,∑ x∈A.filter (fun x=>s x=j), coeff x := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [eq_comm]

end
end JSP960.TrueFourCycle
