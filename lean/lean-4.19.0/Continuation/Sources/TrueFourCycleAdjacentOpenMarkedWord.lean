module

-- Source-only: a positive chronological word with one designated later landing.
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V]

structure AdjacentOpenPositiveStep (V : Type*) [Fintype V] where
  weight : V→V→ℝ
  cap : ℝ
  cap_nonneg : 0≤cap
  weight_nonneg : ∀ x y,0≤weight x y
  row_bound : ∀ x,(∑ y,weight x y)≤cap

def adjacentPositiveWord (f : V→ℝ) : List (AdjacentOpenPositiveStep V)→V→ℝ
  | [], x=>f x
  | M::w,x=>∑ y,M.weight x y*adjacentPositiveWord f w y

def adjacentPositiveWordCap (w : List (AdjacentOpenPositiveStep V)) : ℝ :=
  (w.map AdjacentOpenPositiveStep.cap).prod

theorem adjacent_positive_word_cap_nonneg (w : List (AdjacentOpenPositiveStep V)) :
    0≤adjacentPositiveWordCap w := by
  induction w with
  | nil => norm_num [adjacentPositiveWordCap]
  | cons M w ih =>
    exact mul_nonneg M.cap_nonneg ih

theorem adjacent_positive_word_envelope (w : List (AdjacentOpenPositiveStep V))
    (f : V→ℝ) {R : ℝ} (h0 : ∀ x,0≤f x) (hR : ∀ x,f x≤R) (x : V) :
    0≤adjacentPositiveWord f w x ∧ adjacentPositiveWord f w x≤adjacentPositiveWordCap w*R := by
  induction w generalizing x with
  | nil => simpa [adjacentPositiveWord,adjacentPositiveWordCap] using And.intro (h0 x) (hR x)
  | cons M w ih =>
    constructor
    · exact Finset.sum_nonneg (fun y _=>mul_nonneg (M.weight_nonneg x y) (ih y).1)
    · calc
        _≤∑ y,M.weight x y*(adjacentPositiveWordCap w*R) :=
          Finset.sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (ih y).2 (M.weight_nonneg x y))
        _=(∑ y,M.weight x y)*(adjacentPositiveWordCap w*R) := (Finset.sum_mul _ _ _).symm
        _≤M.cap*(adjacentPositiveWordCap w*R) :=
          mul_le_mul_of_nonneg_right (M.row_bound x)
            (mul_nonneg (adjacent_positive_word_cap_nonneg w) ((h0 x).trans (hR x)))
        _=_ := by simp only [adjacentPositiveWordCap,List.map_cons,List.prod_cons]; ring

def adjacentOpenLaterLanding (target : V→V→Prop)
    (w₀ w₁ : List (AdjacentOpenPositiveStep V)) (M : AdjacentOpenPositiveStep V)
    (w₂ : List (AdjacentOpenPositiveStep V)) (x₀ : V) : ℝ :=
  adjacentPositiveWord
    (fun x=>adjacentPositiveWord (fun u=>∑ y,if u≠x ∧ target x y then
      M.weight u y*adjacentPositiveWord (fun _=>1) w₂ y else 0) w₁ x) w₀ x₀

/-- The earlier label is chosen and retained by this same word, not chosen
independently. Only the designated later row pays the restricted cap.
The event with current label equal to earlier label is omitted here and
belongs to the separate repeat union. Nonordinary steps have their own caps. -/
theorem adjacent_positive_later_landing_bound (target : V→V→Prop)
    (w₀ w₁ : List (AdjacentOpenPositiveStep V)) (M : AdjacentOpenPositiveStep V)
    (w₂ : List (AdjacentOpenPositiveStep V)) (x₀ : V) {q : ℝ} (hq : 0≤q)
    (hRow : ∀ x u,u≠x → (∑ y,if target x y then M.weight u y else 0)≤q) :
    adjacentOpenLaterLanding target w₀ w₁ M w₂ x₀ ≤
      adjacentPositiveWordCap w₀*adjacentPositiveWordCap w₁*q*adjacentPositiveWordCap w₂ := by
  classical
  let F (x u : V) := ∑ y,if u≠x ∧ target x y then
    M.weight u y*adjacentPositiveWord (fun _=>1) w₂ y else 0
  have hRest (y : V) := adjacent_positive_word_envelope w₂ (fun _=>1)
    (fun _=>zero_le_one) (fun _=>le_rfl) y
  have hN (x u : V) : 0≤F x u := by
    unfold F
    apply Finset.sum_nonneg
    intro y _
    split
    · exact mul_nonneg (M.weight_nonneg u y) (hRest y).1
    · exact le_rfl
  have hF (x u : V) : F x u≤q*adjacentPositiveWordCap w₂ := by
    by_cases h : u≠x
    · unfold F
      simp only [ne_eq,h,not_false_eq_true,true_and]
      calc
        _≤∑ y,(if target x y then M.weight u y else 0)*adjacentPositiveWordCap w₂ := by
          apply Finset.sum_le_sum
          intro y _
          by_cases hy : target x y
          · simp only [ite_eq_left hy]
            exact mul_le_mul_of_nonneg_left (by simpa only [mul_one] using (hRest y).2)
              (M.weight_nonneg u y)
          · simp [hy]
        _≤_ := by
          rw [←Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hRow x u h) (adjacent_positive_word_cap_nonneg _)
    · simpa [F,h] using mul_nonneg hq (adjacent_positive_word_cap_nonneg w₂)
  have hMid (x : V) := adjacent_positive_word_envelope w₁ (F x) (hN x) (hF x) x
  change adjacentPositiveWord (fun x=>adjacentPositiveWord (F x) w₁ x) w₀ x₀≤_
  exact (adjacent_positive_word_envelope w₀ (fun x=>adjacentPositiveWord (F x) w₁ x)
    (fun x=>(hMid x).1) (fun x=>(hMid x).2) x₀).2.trans_eq (by ring)

#print axioms adjacent_positive_later_landing_bound
end
end JSP960.TrueFourCycle
