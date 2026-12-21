module

public import Response.Regular.RemainingBound
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Regular
variable {Ω W I A : Type} [DecidableEq W] [DecidableEq A] [Fintype W] [Fintype A]
    [DecidableEq I]

def freeProduct (c : W → A) (y : I → W) (s : Finset I) :=
  ∏ a, ((colourSize c a).descFactorial (s.filter fun j => c (y j) = a).card:ℝ)

theorem free_insert {c : W → A} {y : I → W} (inj : Function.Injective y)
    {s : Finset I} {i : I} (hi : i ∉ s) :
    freeProduct c y (insert i s) = (remaining c y s i).card * freeProduct c y s := by
  unfold freeProduct
  let g := fun a => ((colourSize c a).descFactorial
    (s.filter fun j => c (y j) = a).card:ℝ)
  have e : (∏ a, (if c (y i) = a then ((remaining c y s i).card:ℝ) else 1) * g a)
      = (remaining c y s i).card * ∏ a, g a := by
    rw [prod_mul_distrib,prod_ite_eq,ite_eq_left (mem_univ _)]
  rw [← e]
  refine prod_congr rfl fun a _ => ?_
  rw [filter_insert]
  by_cases h : c (y i) = a
  · subst a
    rw [ite_eq_left rfl,card_insert_of_notMem (by simp [hi]),Nat.descFactorial_succ,
      Nat.cast_mul,ite_eq_left rfl,remaining_count inj]
  · rw [ite_eq_right h,ite_eq_right h,one_mul]

theorem weighted_exposure {t : Finset Ω} {μ : Ω → ℝ} {r : Ω → W → W} {c : W → A}
    (inv : SwitchInvariant t μ r c) (nn : ∀ ω ∈ t, 0 ≤ μ ω)
    {x y : I → W} (inj : Function.Injective y)
    (separate : ∀ i j, c (x i) ≠ c (y j)) (s : Finset I) :
    freeProduct c y s * eventWeight t μ (fun ω => assigned x y s (r ω)) ≤
      ∑ ω ∈ t, μ ω := by
  induction s using Finset.induction_on with
  | empty => simp [freeProduct,eventWeight,assigned]
  | @insert i s hi ih =>
    rw [free_insert inj hi,mul_comm _ (freeProduct _ _ _),mul_assoc]
    exact (mul_le_mul_of_nonneg_left (remaining_bound inv nn inj separate hi)
      (by unfold freeProduct; positivity)).trans ih

end Response.Regular
