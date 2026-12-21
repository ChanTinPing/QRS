module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public import Mathlib.Algebra.Order.Ring.Pow
@[expose] public section

/-!
# A real-arithmetic replacement for ten-point differentiated interpolation

The input is any moment sequence on [0,1]. The discrepancy of the
eight-point midpoint rule has a fixed sign and an elementary envelope,
not a sum of eight independent errors.
-/
noncomputable section
namespace Response.SATModel.Refine

def node (a b c d e f g h : ℝ) : ℝ :=
  (1225*(d+e) - 245*(c+f) + 49*(b+g) - 5*(a+h))/2048

def stencil (u : ℕ → ℝ) (n : ℕ) :=
  node (u n) (u (n+1)) (u (n+2)) (u (n+3))
    (u (n+4)) (u (n+5)) (u (n+6)) (u (n+7))

def remPoly (x : ℝ) :=
  5*x^6+40*x^5+131*x^4+208*x^3+131*x^2+40*x+5

theorem rem_bounds {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 1) :
    0 ≤ remPoly z ∧ remPoly z ≤ 560 := by
  unfold remPoly
  refine ⟨by positivity,?_⟩
  linarith only [hu,pow_le_one₀ (n := 2) hl hu,pow_le_one₀ (n := 3) hl hu,
    pow_le_one₀ (n := 4) hl hu,pow_le_one₀ (n := 5) hl hu,pow_le_one₀ (n := 6) hl hu]

theorem factor (z : ℝ) (n : ℕ) :
    z^(2*n+7) - stencil (fun i => z^(2*i)) n =
      z^(2*n)*(1-z)^8*remPoly z / 2048 := by
  simp only [stencil,node,remPoly,mul_add,pow_add]
  ring

theorem maximum {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : 0 < p) :
    x^p*(1-x) ≤ ((p:ℝ)/(p+1))^(p+1) / p := by
  have h : (0:ℝ) < p := by exact_mod_cast hp
  rcases eq_or_lt_of_le hx with rfl|hx
  · rw [zero_pow hp.ne',zero_mul]
    positivity
  let r := (p:ℝ)/(p+1)
  have hr : 0 < r := by unfold r;positivity
  have hs := one_add_mul_le_pow (show -2 ≤ r/x-1 from by linarith [div_pos hr hx]) (p+1)
  rw [add_sub_cancel,div_pow,le_div_iff₀ (pow_pos hx _)] at hs
  have hid : (1 + ((p+1:ℕ):ℝ)*(r/x-1))*x^(p+1) = x^p*(1-x)*p := by
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    unfold r
    field_simp
    ring
  rw [le_div_iff₀ h]
  exact hid ▸ hs

theorem power_loss {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 1) {p n : ℕ}
    (hp : 0 < p) (hn : p*8 ≤ 2*n) :
    z^(2*n)*(1-z)^8*remPoly z / 2048 ≤
      (((p:ℝ)/(p+1))^(p+1) / p)^8 * 560 / 2048 := by
  have h₀ := pow_le_pow_of_le_one hl hu hn
  have h₁ := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hl p) (sub_nonneg.mpr hu)) (maximum hl hp) 8
  rw [mul_pow,←pow_mul] at h₁
  have h₂ := (mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ (1-z)^8)).trans h₁
  exact div_le_div_of_nonneg_right (mul_le_mul h₂ (rem_bounds hl hu).2
    (rem_bounds hl hu).1 (by positivity)) (by norm_num)

def epsilon (n : ℕ) : ℝ :=
  if n < 96 then 0.00000000000016 else 0.000000000000001

theorem pulse {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 1) {n : ℕ} (hn : 48 ≤ n) :
    0 ≤ z^(2*n+7) - stencil (fun i => z^(2*i)) n ∧
      z^(2*n+7) - stencil (fun i => z^(2*i)) n ≤ epsilon n := by
  rw [factor]
  refine ⟨by have := (rem_bounds hl hu).1;positivity,?_⟩
  unfold epsilon
  split
  · exact (power_loss hl hu (p:=12) (by decide) (by omega)).trans (by norm_num)
  · exact (power_loss hl hu (p:=24) (by decide) (by omega)).trans (by norm_num)

#print axioms pulse
end Response.SATModel.Refine
