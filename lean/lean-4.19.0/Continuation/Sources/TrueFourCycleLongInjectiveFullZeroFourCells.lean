module

public import TrueFourCycleLongInjectiveFullZeroBank
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

inductive LongInjectiveZeroCell
  | positiveShort | positiveLong | emptyShort | emptyLong
  deriving DecidableEq

def longInjectiveZeroCell (L : ℕ) (z : DegreeGateHostMarkedObject) : LongInjectiveZeroCell :=
  if 0<longInjectiveCommonCount z then
    if longInjectiveRawRect L z then .positiveShort else .positiveLong
  else
    if longInjectiveRawRect L z then .emptyShort else .emptyLong

def longInjectiveZeroCellSet
    (L : ℕ) (A : Finset DegreeGateHostMarkedObject) (c : LongInjectiveZeroCell) :
    Finset DegreeGateHostMarkedObject :=
  A.filter (fun z=>longInjectiveZeroCell L z=c)

theorem longInjective_zero_positive_short_iff (L : ℕ) (z : DegreeGateHostMarkedObject) :
    longInjectiveZeroCell L z=.positiveShort ↔ 0<longInjectiveCommonCount z ∧ longInjectiveRawRect L z := by
  unfold longInjectiveZeroCell
  split_ifs <;> simp_all

theorem longInjective_zero_positive_long_iff (L : ℕ) (z : DegreeGateHostMarkedObject) :
    longInjectiveZeroCell L z=.positiveLong ↔ 0<longInjectiveCommonCount z ∧ ¬longInjectiveRawRect L z := by
  unfold longInjectiveZeroCell
  split_ifs <;> simp_all

theorem longInjective_zero_empty_short_iff (L : ℕ) (z : DegreeGateHostMarkedObject) :
    longInjectiveZeroCell L z=.emptyShort ↔ longInjectiveCommonCount z=0 ∧ longInjectiveRawRect L z := by
  unfold longInjectiveZeroCell
  have H : ¬0<longInjectiveCommonCount z↔longInjectiveCommonCount z=0 := by omega
  split_ifs <;> simp_all

theorem longInjective_zero_empty_long_iff (L : ℕ) (z : DegreeGateHostMarkedObject) :
    longInjectiveZeroCell L z=.emptyLong ↔ longInjectiveCommonCount z=0 ∧ ¬longInjectiveRawRect L z := by
  unfold longInjectiveZeroCell
  have H : ¬0<longInjectiveCommonCount z↔longInjectiveCommonCount z=0 := by omega
  split_ifs <;> simp_all

theorem longInjective_zero_cells_disjoint (L : ℕ) (A : Finset DegreeGateHostMarkedObject)
    {c d : LongInjectiveZeroCell} (h : c≠d) :
    Disjoint (longInjectiveZeroCellSet L A c) (longInjectiveZeroCellSet L A d) := by
  apply Finset.disjoint_left.mpr
  intro z hz hw
  exact h ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hw).2)

/-- Literal signed coefficient partition. Both the input bank and
the four output cells keep the original one-orientation list.
Any caller's common factor 2 passes through the identity exactly once. -/
theorem longInjective_zero_four_cells_signed
    (L : ℕ) (A : Finset DegreeGateHostMarkedObject) (f : DegreeGateHostMarkedObject→ℝ) :
    (∑ z∈A,f z)=
      (∑ z∈longInjectiveZeroCellSet L A .positiveShort,f z)+
      (∑ z∈longInjectiveZeroCellSet L A .positiveLong,f z)+
      (∑ z∈longInjectiveZeroCellSet L A .emptyShort,f z)+
      (∑ z∈longInjectiveZeroCellSet L A .emptyLong,f z) := by
  unfold longInjectiveZeroCellSet
  simp only [sum_filter,←sum_add_distrib]
  exact sum_congr rfl (fun z _=>by cases longInjectiveZeroCell L z <;> simp)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
