module

public import CriticalQueryTrueResidualForestChordAncestors
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

theorem forest_raw_mark_row_zero (H : Finset X) (G : SimpleGraph X) (p : Option X)
    (a : ForestShape) (x : X) (hx : x∉forestAllowed H G p) :
    forestRawMarkRow H G a p x=0 := by simp [forestRawMarkRow,hx]

/-- Multiplying the rows one at a time updates the marginal of the
original marked process; the candidate label sum is over the same host. -/
theorem forest_raw_mark_eval_append (H : Finset X) (G : SimpleGraph X)
    (s : List ForestShape) (c : ForestShape) (p : Option X) (y : X) (hs : s≠[]) :
    forestRawMarkEval H G p y (s++[c]) =
      ∑ x∈H,forestRawMarkEval H G p x s * forestRawMarkRow H G c (some x) y := by
  classical
  induction s generalizing p y with
  | nil => exact False.elim (hs rfl)
  | cons a s ih =>
    cases s with
    | nil =>
      simp only [List.cons_append,List.nil_append,forestRawMarkEval]
      apply sum_subset
      · intro x hx
        exact (mem_filter.mp hx).1
      · intro x _ hx
        rw [forest_raw_mark_row_zero H G p a x hx,zero_mul]
    | cons b r =>
      simp only [List.cons_append,forestRawMarkEval]
      have h : ∀ x : X,forestRawMarkEval H G (some x) y (b::(r++[c])) =
          ∑ z∈H,forestRawMarkEval H G (some x) z (b::r)*forestRawMarkRow H G c (some z) y :=
        fun x=>ih (some x) y (List.cons_ne_nil b r)
      simp only [h,mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro z hz
      ring

theorem forest_mark_ancestor_actual_push
    (H : Finset X) (G : SimpleGraph X)
    (hH : ∀ x∈H, (forestAllowed H G (some x)).Nonempty)
    (t : ForestShape) (p : Option X) (hp : (forestAllowed H G p).Nonempty)
    (i : ForestPosition t) (k : ℕ) (y : X) (c : ForestShape)
    (hl : (forestMarkSteps t i).take (k+2)=(forestMarkSteps t i).take (k+1)++[c]) :
    forestMarkProb H G t p (forestMarkAncestor t i (k+1)) y =
      ∑ x∈H,forestMarkProb H G t p (forestMarkAncestor t i k) x*
        forestRawMarkRow H G c (some x) y := by
  rw [forest_mark_actual_path H G hH t p _ y hp,forest_mark_ancestor_step_prefix,hl]
  have ha : (forestMarkSteps t i).take (k+1) ≠ [] := by
    rw [←forest_mark_ancestor_step_prefix]
    intro h
    have hh := forest_mark_steps_length t (forestMarkAncestor t i k)
    rw [h,List.length_nil] at hh
    omega
  rw [forest_raw_mark_eval_append H G _ c p y ha]
  apply sum_congr rfl
  intro x hx
  rw [forest_mark_actual_path H G hH t p _ x hp,forest_mark_ancestor_step_prefix]

end
end JSP960.CriticalQuery.FixedSample
