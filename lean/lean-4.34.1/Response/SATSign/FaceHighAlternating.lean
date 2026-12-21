module

public import Response.SATSign.FaceHighScalar
@[expose] public section

namespace Response.SATSign
open Finset Filter Topology

theorem warningExpAlt (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) :
    (∀ k : ℕ, (∑ i∈range (2*k),(-x)^i/(i.factorial:ℝ))≤Real.exp (-x)) ∧
    ∀ k : ℕ,Real.exp (-x)≤∑ i∈range (2*k+1),(-x)^i/(i.factorial:ℝ) := by
  let f (n : ℕ) := x^n/(n.factorial:ℝ)
  have hS := (NormedSpace.expSeries_div_hasSum_exp (-x))
  rw [← Real.exp_eq_exp_ℝ] at hS
  have he (n : ℕ) : (-x)^n/(n.factorial:ℝ)=(-1)^n*f n := by
    unfold f
    rw [← mul_div_assoc,← mul_pow,neg_one_mul]
  simp only [he] at hS
  have hm : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    unfold f
    apply div_le_div₀ (pow_nonneg hx.1 _) _ (by positivity) _
    · rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hx.1 _) hx.2
    · exact_mod_cast (Nat.factorial_le (Nat.le_succ n))
  constructor <;> intro k
  · simpa only [he] using hm.alternating_series_le_tendsto hS.tendsto_sum_nat k
  · simpa only [he] using hm.tendsto_le_alternating_series hS.tendsto_sum_nat k

theorem warningPsiAlt (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) (k : ℕ) :
    (∑ i∈range (2*k),(-x)^i/((i+1).factorial:ℝ))≤highBluePsi x := by
  by_cases h : x=0
  · subst x
    cases k with
    | zero => simp [highBluePsi]
    | succ k =>
      rw [show 2*(k+1)=2*k+1+1 by omega,sum_range_succ']
      simp [highBluePsi,zero_pow]
  · have H := (warningExpAlt x hx).2 k
    rw [sum_range_succ'] at H
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at H
    have hf : (∑ i∈range (2*k),(-x)^(i+1)/((i+1).factorial:ℝ))=
        -x*(∑ i∈range (2*k),(-x)^i/((i+1).factorial:ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _=>by rw [pow_succ',mul_div_assoc]
    rw [hf] at H
    unfold highBluePsi
    rw [ite_eq_right h]
    apply (le_div_iff₀ (lt_of_le_of_ne hx.1 (Ne.symm h))).2
    nlinarith only [H]

theorem marked_exp_lower {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) :
    (∑ i∈range 6,(-x)^i/(i.factorial:ℝ))≤Real.exp (-x) := (warningExpAlt x hx).1 3

theorem marked_psi_lower {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) :
    (∑ i∈range 6,(-x)^i/((i+1).factorial:ℝ))≤highBluePsi x := warningPsiAlt x hx 3

theorem marked_first_lower {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) :
    1-(∑ i∈range 5,(-x)^i/(i.factorial:ℝ))≤1-Real.exp (-x) :=
  sub_le_sub_left ((warningExpAlt x hx).2 2) _

end Response.SATSign
