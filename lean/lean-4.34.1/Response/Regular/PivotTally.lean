module

public import Response.Regular.PivotDivergence
public import Response.Regular.LowCosts
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {d N : ℕ}

def freq (N : ℕ) (t : X → ℕ) (x : X) := (t x:ℝ) / N

theorem freq_sum {t : X → ℕ} (size : ∑ x, t x = N) (hn : 0 < N) :
    (∑ x, freq N t x) = 1 := by
  unfold freq
  rw [← sum_div,← Nat.cast_sum,size,div_self (by positivity)]

theorem action_ent {t : X → ℕ} (size : ∑ x, t x = N) (hn : 0 < N) :
    action N t = N * Low.ent (freq N t) := by
  have e (x) : (N:ℝ)*(freq N t x * log (freq N t x)) =
      energy (t x) - t x * log N := by
    by_cases h : t x = 0
    · simp [freq,h,energy]
    rw [freq,← mul_assoc,mul_div_cancel₀ _ (by positivity),
      log_div (by positivity) (by positivity),mul_sub,energy]
  rw [action,Low.ent,mul_neg,mul_sum]
  simp only [e,sum_sub_distrib,← sum_mul,← Nat.cast_sum,size,energy]
  ring

theorem tally (f : X → Fin d → A × A) (t : X → ℕ) (N : ℕ) (h : 0 < d) :
    PortLaw (freq N t) f (fun a b => freq (N*d) (joinedCounts f t) (a,b)) := by
  intro g
  let G := Function.uncurry g
  have w (x) : ∑ i, g (f x i).1 (f x i).2 =
      ∑ a, (letterCounts f x a:ℝ)*G a := by
    simp only [letterCounts,Response.ER.Profile.hist_sum,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm (f:=fun a i => if f x i = a then G a else 0)]
    simp [G,Function.uncurry]
  conv_lhs => simp only [w,mul_sum]; rw [sum_comm]
  change _ = _ * (∑ a, ∑ b, freq (N*d) (joinedCounts f t) (a,b) * G (a,b))
  rw [← Fintype.sum_prod_type (fun a => freq (N*d) (joinedCounts f t) a*G a),mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [freq,joinedCounts,Nat.cast_mul,Nat.cast_sum,div_eq_mul_inv,mul_inv,sum_mul,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hd : (d:ℝ) ≠ 0 := by positivity
  by_cases hn : N = 0
  · simp [hn]
  field_simp

end Response.Regular.Pivot
