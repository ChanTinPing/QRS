module

public import TrueFourCycleTetrahedralCore
public import Mathlib.Data.List.Basic
@[expose] public section

/-! The finite effective tetrahedral core has at most one accepted
face, even with heterogeneous exogenous private expiration times.
This is a deterministic chronological statement, not a statement
about independence of the physical process. -/
namespace JSP960.TrueFourCycle
open scoped List
noncomputable section

variable {I R : Type*} [DecidableEq I] [DecidableEq R]

def coreEligible (enabled : Finset I) (bare : I → Bool) (i : I) : Bool :=
  decide (i ∈ enabled) && bare i

def orderedCoreAccepted (support : I → Finset R) (enabled : Finset I)
    (bare : I → Bool) :
    List I → Finset R → List I
  | [], _ => []
  | i::rest, used =>
    if coreEligible enabled bare i && decide (Disjoint used (support i))
    then i :: orderedCoreAccepted support enabled bare rest (used ∪ support i)
    else orderedCoreAccepted support enabled bare rest used

def orderedCoreWinner (enabled : Finset I) (bare : I → Bool) (priorityOrder : List I) :
    Option I :=
  priorityOrder.find? (coreEligible enabled bare)

theorem no_accept_after_shared_resource (support : I → Finset R)
    (hShare : ∀ i j, ∃ e, e ∈ support i ∧ e ∈ support j)
    (enabled : Finset I) (bare : I → Bool) (g : I)
    (used : Finset R) (hg : support g ⊆ used) (ls : List I) :
    orderedCoreAccepted support enabled bare ls used = [] := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    obtain ⟨e,he,hi⟩ := hShare g i
    have hN : ¬ Disjoint used (support i) :=
      fun hd => Finset.disjoint_left.mp hd (hg he) hi
    simp [orderedCoreAccepted,hN,ih]

theorem actual_effective_ordered_gate_run_eq_first_eligible
    (support : I → Finset R) (hShare : ∀ i j, ∃ e, e ∈ support i ∧ e ∈ support j)
    (enabled : Finset I) (bare : I → Bool) (ls : List I) :
    orderedCoreAccepted support enabled bare ls ∅ =
      (orderedCoreWinner enabled bare ls).toList := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    cases h : coreEligible enabled bare i
    · change orderedCoreAccepted support enabled bare (i::ls) ∅ =
        ((i::ls).find? (coreEligible enabled bare)).toList
      simpa [orderedCoreAccepted,orderedCoreWinner,h] using ih
    · have hh := no_accept_after_shared_resource support hShare enabled bare i
        (support i) Finset.Subset.rfl ls
      change orderedCoreAccepted support enabled bare (i::ls) ∅ =
        ((i::ls).find? (coreEligible enabled bare)).toList
      simp [orderedCoreAccepted,h,hh]

theorem orderedCoreWinner_ignore_bare_dead
    (enabled : Finset I) (bare : I → Bool) (ls : List I) (i : I) (hi : bare i = false) :
    orderedCoreWinner (insert i enabled) bare ls = orderedCoreWinner (enabled.erase i) bare ls := by
  unfold orderedCoreWinner
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [coreEligible,hi]
  · simp [coreEligible,h]

/-- The observations of any set of roots and any cut times inherit
invariance under an exogenously dead gate as long as the observations
use the single accepted winner and the same external lifetimes. -/
theorem orderedCoreObservable_ignore_bare_dead {V : Type*}
    (readout : Option I → V) (enabled : Finset I) (bare : I → Bool)
    (ls : List I) (i : I) (hi : bare i = false) :
    readout (orderedCoreWinner (insert i enabled) bare ls) =
      readout (orderedCoreWinner (enabled.erase i) bare ls) :=
  congrArg readout (orderedCoreWinner_ignore_bare_dead enabled bare ls i hi)

end
end JSP960.TrueFourCycle

