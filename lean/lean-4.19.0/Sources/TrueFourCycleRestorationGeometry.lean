module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
@[expose] public section

/-! The exact four-vertex internal support classification in the true
C4 restoration. This is a finite checker replayed by the Lean kernel,
not an asymptotic probability or a native oracle. -/
namespace JSP960.TrueFourCycle

abbrev RimLabel := Fin 4
abbrev InternalTag := Fin 4
abbrev K4Edge := Fin 6

def rimEdge (a : RimLabel) : K4Edge := ⟨a.val,a.isLt.trans_le (by decide)⟩

def tagArms (T : InternalTag) : Finset RimLabel :=
  if T = 0 then {0,1} else if T = 1 then {2,3} else if T = 2 then {0,3} else {1,2}

def tagChord (T : InternalTag) : K4Edge :=
  if T = 0 ∨ T = 1 then 4 else 5

def tagEdges (T : InternalTag) : Finset K4Edge :=
  insert (tagChord T) ((tagArms T).image rimEdge)

def restorationSupport (S : Finset RimLabel) (J : Finset InternalTag) : Finset K4Edge :=
  S.image rimEdge ∪ J.biUnion tagEdges

def restorationExponent (S : Finset RimLabel) (J : Finset InternalTag) : ℕ :=
  (restorationSupport S J).card + (4-S.card)

def leadingRestoration (S : Finset RimLabel) (J : Finset InternalTag) : Prop :=
  (∃ T : InternalTag, J = {T} ∧ tagArms T ⊆ S) ∨
    (S = Finset.univ ∧ (J = {0,1} ∨ J = {2,3}))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem restoration_exponents_kernel_checked :
    ∀ (S : Finset RimLabel) (J : Finset InternalTag), J.Nonempty →
      5 ≤ restorationExponent S J ∧
      (restorationExponent S J = 5 ↔ leadingRestoration S J) := by
  unfold leadingRestoration
  decide +revert

theorem restoration_nonleading_ge_six (S : Finset RimLabel) (J : Finset InternalTag)
    (hJ : J.Nonempty) (h : ¬leadingRestoration S J) :
    6 ≤ restorationExponent S J := by
  obtain ⟨hlo,hiff⟩ := restoration_exponents_kernel_checked S J hJ
  have hn : restorationExponent S J ≠ 5 := fun he => h (hiff.mp he)
  exact Nat.succ_le_of_lt (lt_of_le_of_ne hlo (Ne.symm hn))

end JSP960.TrueFourCycle
