module

public import Response.QRS.Gram.Core
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section

/-!
# Common real coordinates for a signed log test

A local certificate has one positive square and a bank of negative
squares. The vectors need not already be normalized. Only strict
self-compatibility inside a single positive sheet is used.
-/
noncomputable section
namespace Response.QRS.Gram
open Finset Real

variable {X ι J : Type} [Fintype ι] [Fintype J]

def dot (u : X → J → ℝ) (x y : X) := ∑ j, u x j * u y j

theorem dot_abs {u : X → J → ℝ} {x y : X}
    (hx : dot u x x < 1) (hy : dot u y y < 1) : |dot u x y| < 1 := by
  have hm : 0 ≤ ∑ j, (u x j - u y j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ ∑ j, (u x j + u y j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,add_sq] at hm hp
  simp only [sq,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum] at hm hp
  unfold dot at *
  rw [abs_lt]
  constructor <;> linarith only [hm,hp,hx,hy]

theorem dot_powers (u : X → J → ℝ) (x : ι → X) (n : ℕ) (c : ι → ℝ) :
    0 ≤ energy (fun p q => dot u p q ^ n) c x := by
  induction n generalizing c with
  | zero =>
    have h := sq_nonneg (∑ i, c i)
    simpa only [energy,cross,pow_zero,mul_one,sq,sum_mul_sum] using h
  | succ n ih =>
    have h : 0 ≤ ∑ j, energy (fun p q => dot u p q ^ n) (fun i => u (x i) j * c i) x :=
      sum_nonneg fun j _ => ih _
    convert h using 1
    simp only [energy,cross,pow_succ]
    rw [sum_comm (s := (univ : Finset J))]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s := (univ : Finset J))]
    apply sum_congr rfl
    intro j _
    conv_lhs => rhs;rhs;unfold dot
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

/-- Cost for any real compatibility t. Lean uses Real.log 0 = 0 and
Real.log t = Real.log |t| for t < 0. Thus zero costs zero and a negative
compatibility has the same cost as its absolute value. -/
def logCost (b : X → X → ℝ) (x y : X) := -Real.log (b x y)

theorem log_series {b : X → X → ℝ} (s : X → ℝ) (u : X → J → ℝ)
    (hs : ∀ x, 0 < s x) (hu : ∀ x, dot u x x < 1)
    (hb : ∀ x y, b x y = s x * s y * (1-dot u x y)) (x : ι → X)
    {c : ι → ℝ} (hc : ∑ i, c i = 0) :
    HasSum (fun n : ℕ => energy (fun p q => dot u p q ^ (n+1)) c x / ((n:ℝ)+1))
      (energy (logCost b) c x) := by
  have fac (i j : ι) : logCost b (x i) (x j) =
      -log (1-dot u (x i) (x j)) - log (s (x i)) - log (s (x j)) := by
    have h : 0 < 1-dot u (x i) (x j) := sub_pos.mpr (abs_lt.mp (dot_abs (hu _) (hu _))).2
    rw [logCost,hb,log_mul (mul_pos (hs _) (hs _)).ne' h.ne',log_mul (hs _).ne' (hs _).ne']
    ring
  have trivial1 : (∑ i, ∑ j, c i*c j * log (s (x i))) = 0 := by
    simp only [← sum_mul,←mul_sum,hc,mul_zero,zero_mul,sum_const_zero]
  have trivial2 : (∑ i, ∑ j, c i*c j * log (s (x j))) = 0 := by
    rw [sum_comm]
    simp only [← sum_mul,hc,zero_mul,sum_const_zero]
  simp only [energy,cross,fac,mul_sub,sum_sub_distrib,trivial1,trivial2,sub_zero]
  have hseries := hasSum_sum (s := univ) fun i _ => hasSum_sum (s := univ) fun j _ =>
     (hasSum_pow_div_log_of_abs_lt_one (dot_abs (hu (x i)) (hu (x j)))).mul_left (c i * c j)
  apply hseries.congr_fun
  intro n
  simp only [div_eq_mul_inv,sum_mul,mul_assoc]

theorem positive_chart {b : X → X → ℝ} (s : X → ℝ) (u : X → J → ℝ)
    (hs : ∀ x, 0 < s x) (hu : ∀ x, dot u x x < 1)
    (hb : ∀ x y, b x y = s x * s y * (1-dot u x y)) : Positive (logCost b) := by
  intro ι _ c x hc
  rw [← (log_series s u hs hu hb x hc).tsum_eq]
  exact tsum_nonneg fun n => div_nonneg (dot_powers u x (n+1) c) (by positivity)

#print axioms positive_chart
end Response.QRS.Gram
