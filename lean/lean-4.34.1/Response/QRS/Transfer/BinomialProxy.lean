module

public import Response.QRS.Transfer.PaidTree
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

open scoped NNReal Classical
open Finset Polynomial
noncomputable section
namespace Response.QRS.PaidPath.Binomial

/-!
A degree-(m+1) proxy for k+1 selected completions. In a fixed cell a
dominates every one-record fee s, and a ≤ 2s + R. Weight the exact paid
vector by the probability of at least k successes in m trials of chance
s/a. Every surviving term has all its denominators cancelled. Missing mass
is bounded for the whole tuple law at once.
-/

def factor (m k : ℕ) (a s : ℝ) : ℝ :=
  (∑ j ∈ range (m + 1), if k ≤ j then s^j * (a-s)^(m-j) * (m.choose j : ℝ) else 0) / a^m

def tail (m k : ℕ) : ℝ := 2^k * (5/6 : ℝ)^m

theorem tail_nonneg (m k : ℕ) : 0 ≤ tail m k := by unfold tail; positivity

theorem factor_mem {a s : ℝ} (m k : ℕ) (hs : 0 ≤ s) (ha : s ≤ a) :
    factor m k a s ∈ Set.Icc (0 : ℝ) 1 := by
  have h₀ := hs.trans ha
  have h₁ := sub_nonneg.mpr ha
  let f (j : ℕ) := s^j * (a-s)^(m-j) * (m.choose j : ℝ)
  have h (j : ℕ) : 0 ≤ f j := by unfold f; positivity
  have ht : (∑ j ∈ range (m+1), f j) = a^m := by
    unfold f
    rw [← add_pow, add_sub_cancel]
  have e : (∑ j ∈ range (m+1), if k ≤ j then f j else 0) ≤ a^m := by
    exact le_trans (sum_le_sum fun j _ => by split; exact le_rfl; exact h j) ht.le
  constructor
  · exact div_nonneg (sum_nonneg fun j _ => by split; exact h j; exact le_rfl)
      (pow_nonneg h₀ _)
  · exact div_le_one_of_le₀ e (pow_nonneg h₀ _)

private theorem failure_sum {a s : ℝ} (m k : ℕ) (hs : 0 ≤ s) (ha : s ≤ a) :
    a^m - (∑ j ∈ range (m+1), if k ≤ j then
      s^j * (a-s)^(m-j) * (m.choose j : ℝ) else 0) ≤
      2^k * (s/2+(a-s))^m := by
  have h₁ := sub_nonneg.mpr ha
  conv_lhs =>
    arg 1
    rw [show a^m = (s+(a-s))^m by rw [add_sub_cancel], add_pow]
  rw [← sum_sub_distrib, add_pow, mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · rw [sub_self]
    positivity
  · next hj =>
    rw [sub_zero]
    have h : 2^j * ((s/2)^j * (a-s)^(m-j) * (m.choose j : ℝ)) =
        s^j * (a-s)^(m-j) * (m.choose j : ℝ) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact h.ge.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)) (by positivity))

theorem lost_mass {a s R : ℝ} (m k : ℕ) (hs : 0 ≤ s) (ha : s ≤ a)
    (hR : 0 ≤ R) (hc : a ≤ 2*s + R) :
    (1 - factor m k a s) * s ≤ R + tail m k * s := by
  by_cases h : s ≤ R
  · have hh := mul_nonneg (factor_mem m k hs ha).1 hs
    have he := mul_nonneg (tail_nonneg m k) hs
    linarith only [h, hh, he]
  have hpos : 0 < a := (lt_of_le_of_lt hR (not_le.mp h)).trans_le ha
  have hrel : 1 - factor m k a s ≤ tail m k := by
    unfold factor tail
    rw [← div_self (pow_pos hpos m).ne', ← sub_div, div_le_iff₀ (pow_pos hpos m),
      mul_assoc, ← mul_pow]
    exact (failure_sum m k hs ha).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity))
  exact (mul_le_mul_of_nonneg_right hrel hs).trans (le_add_of_nonneg_left hR)

variable {B : Type} [Fintype B]

/-- The same scalar factor multiplies every word. -/
def proxy (m k : ℕ) (a : ℝ) (y : Mass B) (u : Fin (k+1) → B) : ℝ :=
  factor m k a (massTotal y) * (paid (k+1) y u : ℝ)

theorem proxy_error (m k : ℕ) (a R : ℝ) (y : Mass B)
    (ha : (massTotal y : ℝ) ≤ a) (hR : 0 ≤ R)
    (hc : a ≤ 2*(massTotal y : ℝ) + R) :
    ∑ u, |(paid (k+1) y u : ℝ) - proxy m k a y u| ≤
      R + tail m k * (massTotal y : ℝ) := by
  have hs := (massTotal y).coe_nonneg
  have e (u : Fin (k+1) → B) :
      |(paid (k+1) y u : ℝ) - proxy m k a y u| =
      (1 - factor m k a (massTotal y)) * (paid (k+1) y u : ℝ) := by
    unfold proxy
    rw [abs_of_nonneg, sub_mul, one_mul]
    exact sub_nonneg.mpr (mul_le_of_le_one_left (paid _ _ _).coe_nonneg
      (factor_mem m k hs ha).2)
  simp only [e, ← mul_sum, ← NNReal.coe_sum, paid_total]
  exact lost_mass m k hs ha hR hc

private theorem paid_power {k j : ℕ} (h : k ≤ j) (y : Mass B) (u : Fin (k+1) → B) :
    (massTotal y : ℝ)^j * (paid (k+1) y u : ℝ) =
      (∏ i, (y (u i) : ℝ)) * (massTotal y : ℝ)^(j-k) := by
  have he : ∏ i, y (u i) = massTotal y ^ (k+1) * ∏ i, normalizeMass y (u i) := by
    calc
      _ = ∏ i, (massTotal y * normalizeMass y (u i)) := by simp only [normalized_weighted]
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [← NNReal.coe_prod, he]
  simp only [paid, NNReal.coe_mul, NNReal.coe_pow]
  have e : (massTotal y : ℝ)^j = (massTotal y : ℝ)^k * (massTotal y : ℝ)^(j-k) :=
    by rw [← pow_add, Nat.add_sub_of_le h]
  rw [e, pow_succ]
  ring

private theorem affine_power_le {f : ℝ[X]} (h : f.natDegree ≤ 1) (n : ℕ) :
    (f ^ n).natDegree ≤ n := by
  exact natDegree_pow_le.trans (by simpa only [mul_one] using Nat.mul_le_mul_left n h)

/-- On an affine family of response vectors the proxy is a polynomial.
It stays defined even if a record is killed (or an entire cell has fee zero). -/
theorem proxy_poly (m k : ℕ) (a : ℝ) (x y : Mass B) (u : Fin (k+1) → B) :
    ∃ P : ℝ[X], P.natDegree ≤ m + 1 ∧
      ∀ t : ℝ≥0, P.eval (t:ℝ) = proxy m k a (x + t • y) u := by
  let l (i : Fin (k+1)) : ℝ[X] := C (x (u i) : ℝ) + X * C (y (u i) : ℝ)
  let s : ℝ[X] := C (massTotal x : ℝ) + X * C (massTotal y : ℝ)
  let g (j : ℕ) : ℝ[X] :=
    if k ≤ j then
      (∏ i, l i) * s^(j-k) * (C a - s)^(m-j) * C (m.choose j : ℝ)
    else 0
  refine ⟨(∑ j ∈ range (m+1), g j) * C (a^m)⁻¹, ?_, ?_⟩
  · refine (natDegree_mul_C_le _ _).trans (natDegree_sum_le_of_forall_le _ _ ?_)
    intro j hj
    have hs : s.natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp)
        ((natDegree_mul_C_le _ _).trans natDegree_X.le))
    have hg : (C a - s).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) hs)
    have hl (i : Fin (k+1)) : (l i).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp)
        ((natDegree_mul_C_le _ _).trans natDegree_X.le))
    have hp : (∏ i, l i).natDegree ≤ k + 1 := by
      simpa using (natDegree_prod_le univ l).trans (sum_le_sum (fun i _ => hl i))
    unfold g
    split
    · refine (natDegree_mul_C_le _ _).trans ((natDegree_mul_le).trans ?_)
      refine le_trans (add_le_add ((natDegree_mul_le).trans
        (add_le_add hp (affine_power_le hs (j-k)))) (affine_power_le hg (m-j))) ?_
      have hm := mem_range.mp hj
      omega
    · simp
  · intro t
    have he : s.eval (t:ℝ) = (massTotal (x + t • y) : ℝ) := by
      simp only [s, eval_add, eval_C, eval_mul, eval_X, massTotal,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
        NNReal.coe_add, NNReal.coe_mul]
    have hl (i : Fin (k+1)) : (l i).eval (t:ℝ) = ((x + t • y) (u i) : ℝ) := by
      simp only [l, eval_add, eval_C, eval_mul, eval_X, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
    rw [eval_mul, eval_C, eval_finsetSum, proxy, factor, div_eq_mul_inv,
      mul_right_comm _ (a^m)⁻¹]
    refine congrArg (· * (a^m)⁻¹) ?_
    rw [sum_mul]
    refine sum_congr rfl ?_
    intro j _
    unfold g
    by_cases h : k ≤ j
    · simp only [ite_eq_left h, eval_mul, eval_pow, eval_sub, eval_C, eval_prod, he, hl]
      rw [← paid_power h]
      ring
    · simp [h]

end Response.QRS.PaidPath.Binomial
