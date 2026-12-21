module

public import Response.ER.Coins
@[expose] public section
open Finset
noncomputable section
namespace Response.ER.Fixed
variable {I : Type} [DecidableEq I] (s : Finset I) (p : ℝ)

theorem constant (c : ℝ) : coin s p (fun _ => c) = c := by
  induction s using Finset.induction_on with
  | empty => rw [coin_empty]
  | @insert i s hi ih => rw [coin_insert hi,ih]; ring

theorem deviation (x : ℝ) :
    coin s p (fun t => ((t.card:ℝ)-x)^2) =
      s.card*p*(1-p) + (s.card*p-x)^2 := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [coin_empty]
  | @insert i s hi ih =>
    have he : coin s p (fun t => (((insert i t).card:ℝ)-x)^2) =
        coin s p (fun t => ((t.card:ℝ)-(x-1))^2) := by
      apply sum_congr rfl
      intro t ht
      have h : i ∉ t := fun hh => hi (mem_powerset.mp ht hh)
      simp only [card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
      ring
    rw [coin_insert hi,he,ih,ih,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    ring

theorem affine (f g : Finset I → ℝ) (c : ℝ) :
    coin s p (fun t => f t + c*g t) = coin s p f + c*coin s p g := by
  simp only [coin,mul_add,sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro t _
  ring

theorem compare {f g : Finset I → ℝ} {c : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ t ⊆ s, f t ≤ g t + c*((t.card:ℝ)-s.card*p)^2) :
    coin s p f ≤ coin s p g + c*(s.card*p*(1-p)) := by
  have ht : coin s p f ≤ coin s p (fun t => g t + c*((t.card:ℝ)-s.card*p)^2) := by
    apply sum_le_sum
    intro t ht
    exact mul_le_mul_of_nonneg_left (h t (mem_powerset.mp ht))
      (mul_nonneg (prod_nonneg fun _ _ => hp.1) (prod_nonneg fun _ _ => sub_nonneg.mpr hp.2))
  simpa only [affine,deviation,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] using ht
end Response.ER.Fixed
