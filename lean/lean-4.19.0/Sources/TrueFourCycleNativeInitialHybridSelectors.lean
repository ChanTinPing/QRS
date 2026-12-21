module

public import TrueFourCycleNativeInitialRawAveragedBudget
@[expose] public section

/-! The published raw finite telescope and the actual scoped tape
are precisely the same coordinates. The endpoint lanes use their
original full and prefix hybrids, respectively; a branch-context
change never manufactures a further master array. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
variable {Q : Type*} {d : ℕ}

def ordinalMasterTape (num : Q≃Fin d) (x : Q×Bool→ℝ) : RawTwoTape d :=
  fun z=>x (num.symm z.1,z.2)

def scopedFullSelector (num : Q≃Fin d) (pivot : Fin d) (swap : Bool) (q : Q) : Bool :=
  if num q=pivot then swap else false

def scopedPrefixSelector (num : Q≃Fin d) (r : ℕ) (q : Q) : Bool :=
  decide (r≤(num q).val)

theorem ordinal_telescope_full_original_lane
    (num : Q≃Fin d) (x : Q×Bool→ℝ) (i j : Fin d) :
    hybrid (ordinalMasterTape num x) d j =
      x (num.symm j,scopedFullSelector num i false (num.symm j)) := by
  simp [hybrid,j.isLt,ordinalMasterTape,scopedFullSelector]

theorem ordinal_telescope_full_swapped_lane
    (num : Q≃Fin d) (x : Q×Bool→ℝ) (i j : Fin d) :
    hybrid (pointSwap i (ordinalMasterTape num x)) d j =
      x (num.symm j,scopedFullSelector num i true (num.symm j)) := by
  rw [show hybrid (pointSwap i (ordinalMasterTape num x)) d j=
    (pointSwap i (ordinalMasterTape num x)) (j,false) by simp [hybrid,j.isLt]]
  by_cases h : j=i
  · subst j
    simp [pointSwap_apply,pointSwapIndex,scopedFullSelector,ordinalMasterTape]
  · rw [pointSwap_apply,pointSwapIndex,Equiv.swap_apply_of_ne_of_ne]
    · simp [scopedFullSelector,h,ordinalMasterTape]
    · intro hEq; exact h (congrArg Prod.fst hEq)
    · intro hEq; exact h (congrArg Prod.fst hEq)

theorem ordinal_telescope_prefix_lane
    (num : Q≃Fin d) (x : Q×Bool→ℝ) (r : ℕ) (j : Fin d) :
    hybrid (ordinalMasterTape num x) r j =
      x (num.symm j,scopedPrefixSelector num r (num.symm j)) := by
  by_cases h : j.val<r
  · simp [hybrid,h,ordinalMasterTape,scopedPrefixSelector,not_le.mpr h]
  · simp [hybrid,h,ordinalMasterTape,scopedPrefixSelector,not_lt.mp h]

theorem scoped_full_selectors_agree_off_current_pivot
    (num : Q≃Fin d) (i : Fin d) (q : Q) (hq : q≠num.symm i) :
    scopedFullSelector num i false q=scopedFullSelector num i true q := by
  have h : num q≠i := fun h=>hq (num.apply_eq_iff_eq_symm_apply.mp h)
  simp [scopedFullSelector,h]

theorem scoped_prefix_selectors_agree_off_current_pivot
    (num : Q≃Fin d) (i : Fin d) (q : Q) (hq : q≠num.symm i) :
    scopedPrefixSelector num (i.val+1) q=scopedPrefixSelector num i.val q := by
  have h : (num q).val≠i.val := fun h=>hq (num.apply_eq_iff_eq_symm_apply.mp (Fin.ext h))
  have h' : (i.val+1≤(num q).val)↔i.val≤(num q).val := by omega
  simp [scopedPrefixSelector,h']

end
end JSP960.TrueFourCycle

