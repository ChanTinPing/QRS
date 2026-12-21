module

public import TrueFourCycleEffectiveCoreChronology
public import TrueFourCycleEffectiveFirstWinner
@[expose] public section

/-! Native chronological effective tetrahedral core. The first bare
eligible factor removes its whole support. Every other enabled factor
meets that support, so no later factor creates another removal.
This supplies the chronological interpretation of the exact
first-winner signed formulas. -/
namespace JSP960.TrueFourCycle
open scoped List
noncomputable section

variable {G V : Type*} [DecidableEq V]

theorem effectiveCoreRun_no_possible_jump (support : G → Finset V) (bare : G → Bool)
    (live : Finset V) (order : List G)
    (h : ∀ g ∈ order, ¬ (bare g = true ∧ support g ⊆ live)) :
    effectiveCoreRun support bare live order = live := by
  induction order with
  | nil => rfl
  | cons g gs ih =>
    change effectiveCoreRun support bare (effectiveCoreJump support bare live g) gs = live
    have hh : effectiveCoreJump support bare live g = live := by
      unfold effectiveCoreJump
      apply if_neg
      simpa only [Bool.and_eq_true,decide_eq_true_eq] using h g List.mem_cons_self
    rw [hh]
    exact ih (fun f hf => h f (List.mem_cons_of_mem _ hf))

variable [Fintype V]

theorem effective_core_native_first_winner
    (support : G → Finset V) (bare : G → Bool) (order : List G)
    (hMeet : order.Pairwise (fun f g => ¬ Disjoint (support f) (support g))) :
    effectiveCoreRun support bare Finset.univ order =
      match order.find? bare with
      | none => Finset.univ
      | some g => Finset.univ \ support g := by
  induction order with
  | nil => rfl
  | cons g gs ih =>
    have hPair := List.pairwise_cons.mp hMeet
    by_cases hG : bare g = true
    · have hStep : effectiveCoreJump support bare Finset.univ g = Finset.univ \ support g := by
        simp [effectiveCoreJump,hG]
      change effectiveCoreRun support bare (effectiveCoreJump support bare Finset.univ g) gs = _
      rw [hStep,List.find?_cons]
      simp only [hG,if_true]
      apply effectiveCoreRun_no_possible_jump
      intro f hf hStep
      apply hPair.1 f hf
      rw [Finset.disjoint_left]
      intro e heG heF
      exact (Finset.mem_sdiff.mp (hStep.2 heF)).2 heG
    · have hStep : effectiveCoreJump support bare Finset.univ g = Finset.univ := by
        simp [effectiveCoreJump,Bool.eq_false_of_not_eq_true hG]
      change effectiveCoreRun support bare (effectiveCoreJump support bare Finset.univ g) gs = _
      rw [hStep,List.find?_cons]
      simp only [Bool.eq_false_of_not_eq_true hG,if_false]
      exact ih hPair.2

end
end JSP960.TrueFourCycle
