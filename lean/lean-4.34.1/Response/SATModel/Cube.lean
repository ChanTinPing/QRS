module

public import Response.SATModel.Proper
@[expose] public section

/-!
One-clause convexity, without copies of the optimization problem. A row
of a 0/1 matrix specifies the literals frozen false in every minimizer
of a given background. Arbitrary positive weights on the literal names
are retained in the induction: reading one more row multiplies those
weights by the corresponding row. Thus the induction has fixed dimension.
-/

noncomputable section
namespace Response.SATModel.Upper

open Finset
open scoped BigOperators

variable {A I : Type} [Fintype A] [Fintype I]

structure Mix (A : Type) [Fintype A] where
  w : A → ℝ
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1

namespace Mix

def mean (P : Mix A) (f : A → ℝ) : ℝ := ∑ a, P.w a * f a

theorem const (P : Mix A) (c : ℝ) : P.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul,P.total,one_mul]

theorem mul (P : Mix A) (c : ℝ) (f : A → ℝ) :
    P.mean (fun a => c*f a) = c * P.mean f := by
  simp only [mean,mul_sum,mul_left_comm c]

theorem add (P : Mix A) (f g : A → ℝ) :
    P.mean (fun a => f a+g a) = P.mean f + P.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem sub (P : Mix A) (f g : A → ℝ) :
    P.mean (fun a => f a-g a) = P.mean f - P.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem mono (P : Mix A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : P.mean f ≤ P.mean g :=
  sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nn a))

theorem unit (P : Mix A) {f : A → ℝ} (h : ∀ a, f a ∈ Set.Icc (0:ℝ) 1) :
    P.mean f ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact (P.const 0).symm.le.trans (P.mono fun a => (h a).1)
  · exact (P.mono fun a => (h a).2).trans_eq (P.const 1)

theorem comm (P : Mix A) (f : A → I → ℝ) :
    P.mean (fun a => 𝔼 i : I, f a i) = 𝔼 i : I, P.mean (fun a => f a i) := by
  simp only [mean,mul_expect,expect_sum_comm]

end Mix

theorem prod_cube (v : I → ℝ) (m : ℕ) :
    (𝔼 c : Fin m → I, ∏ i, v (c i)) = (𝔼 i, v i)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [expect_cons]
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,← mul_expect,ih,← expect_mul,pow_succ']

def triple (f : A → I → ℝ) (c : Fin 3 → I) (a : A) : ℝ := ∏ i, f a (c i)

theorem weighted_cube (P : Mix A) (f : A → I → ℝ) (hf : ∀ a i, 0 ≤ f a i)
    (s : ℕ) {r : ℝ} (hr : 0 ≤ r) (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) :
    3*r^2 * (𝔼 i, v i * (P.mean fun a => f a i)^s) ≤
      (𝔼 c : Fin 3 → I, (∏ i, v (c i)) * (P.mean (triple f c))^s) + 2*r^3 := by
  induction s generalizing v with
  | zero =>
    simp only [pow_zero,mul_one,prod_cube]
    have he := expect_nonneg (s := univ) (fun i _ => hv i)
    linarith only [mul_nonneg (sq_nonneg ((𝔼 i, v i)-r))
      (add_nonneg he (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr))]
  | succ s ih =>
    have h := P.mono (fun a => ih (fun i => v i * f a i)
      (fun i => mul_nonneg (hv _) (hf a _)))
    have h1 (g : A → ℝ) (b : ℝ) :
        P.mean (fun a => b * g a * (P.mean g)^s) = b * (P.mean g)^(s+1) := by
      rw [pow_succ]
      simp only [mul_right_comm b _ ((P.mean g)^s),Mix.mul,mul_assoc]
    simp only [Mix.mul,Mix.add,Mix.const,Mix.comm,prod_mul_distrib] at h
    unfold triple at *
    simp only [h1] at h
    exact h

theorem cube (P : Mix A) (f : A → I → ℝ) (hf : ∀ a i, 0 ≤ f a i)
    (s : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    3*r^2 * (𝔼 i, (P.mean fun a => f a i)^s) ≤
      (𝔼 c : Fin 3 → I, (P.mean (triple f c))^s) + 2*r^3 := by
  simpa using weighted_cube P f hf s hr (fun _ => 1) (fun _ => zero_le_one)

#print axioms cube

end Response.SATModel.Upper
