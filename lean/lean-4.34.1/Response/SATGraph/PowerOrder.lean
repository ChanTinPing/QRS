module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
# Exponent bookkeeping for deterministic allowances

Upper bounds are on nonnegative terms only. Every use of a subtraction
also pays for the support needed in the following denominator.
-/

open scoped Classical Topology
open Finset Filter Real
noncomputable section
namespace Response.SATGraph
namespace Powers

structure Hi (R x : ℝ) (a : ℤ) : Prop where
  nn : 0 ≤ x
  bound : x ≤ R ^ a

structure Lo (R x : ℝ) (a : ℤ) : Prop where
  bound : R ^ a ≤ x

variable {R x y : ℝ} {a b c : ℤ}
variable [large : Fact (2 ≤ R)]

theorem r2 (R : ℝ) [h : Fact (2 ≤ R)] : 2 ≤ R := h.out

theorem r1 (R : ℝ) [Fact (2 ≤ R)] : 1 < R := one_lt_two.trans_le (r2 R)
theorem r0 (R : ℝ) [Fact (2 ≤ R)] : 0 < R := zero_lt_one.trans (r1 R)

theorem power_le (R : ℝ) [Fact (2 ≤ R)] (h : a ≤ b) :
    R ^ a ≤ R ^ b := zpow_le_zpow_right₀ (r1 R).le h

theorem power_hi (R : ℝ) [Fact (2 ≤ R)] (p : ℤ) : Hi R (R ^ p) p :=
  ⟨(zpow_pos (r0 R) _).le,le_rfl⟩

omit large in
theorem power_lo (R : ℝ) (p : ℤ) : Lo R (R ^ p) p := ⟨le_rfl⟩

theorem base_hi (R : ℝ) [Fact (2 ≤ R)] : Hi R R 1 :=
  ⟨(r0 R).le,(zpow_one _).symm.le⟩

theorem uni (R : ℝ) : Hi R 1 0 := ⟨zero_le_one,(zpow_zero _).symm.le⟩

theorem cast_hi (t n : ℕ) : Hi t ((t^n:ℕ):ℝ) n :=
  ⟨by positivity,by rw [Nat.cast_pow,zpow_natCast]⟩

theorem cast_lo (t n : ℕ) : Lo t ((t^n:ℕ):ℝ) n :=
  ⟨by rw [Nat.cast_pow,zpow_natCast]⟩

namespace Lo
theorem pos (h : Lo R x a) : 0 < x := (zpow_pos (r0 R) _).trans_le h.bound
theorem nn (h : Lo R x a) : 0 ≤ x := h.pos.le

omit large in
theorem relax (h : Lo R x a) (he : x ≤ y) : Lo R y a :=
  ⟨h.bound.trans he⟩

theorem lower (h : Lo R x a) (hle : b ≤ a) : Lo R x b :=
  ⟨(power_le R hle).trans h.bound⟩

theorem mul (h : Lo R x a) (g : Lo R y b) : Lo R (x*y) (a+b) := by
  refine ⟨?_⟩
  rw [zpow_add₀ (r0 R).ne']
  exact mul_le_mul h.bound g.bound (zpow_pos (r0 R) _).le h.nn

theorem sub (h : Lo R x a) (g : Hi R y b) (hle : b < a) : Lo R (x-y) (a-1) := by
  have hm := g.bound.trans (power_le R (show b ≤ a-1 by omega))
  refine ⟨le_sub_iff_add_le.mpr ?_⟩
  refine (add_le_add le_rfl hm).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (r2 R) (zpow_pos (r0 R) _).le).trans ?_
  rw [← zpow_one_add₀ (r0 R).ne',show 1+(a-1)=a by omega]
  exact h.bound

theorem root (h : Lo R x a) (hp : b+b ≤ a) : Lo R (Real.sqrt x) b := by
  refine ⟨(Real.le_sqrt (zpow_pos (r0 R) b).le h.nn).mpr ?_⟩
  rw [sq,← zpow_add₀ (r0 R).ne']
  exact (h.lower hp).bound

end Lo

namespace Hi
omit large in
theorem relax (h : Hi R x a) (hn : 0 ≤ y) (he : y ≤ x) : Hi R y a :=
  ⟨hn,he.trans h.bound⟩

theorem raise (h : Hi R x a) (hle : a ≤ b) : Hi R x b :=
  ⟨h.nn,h.bound.trans (power_le R hle)⟩
theorem le (h : Hi R x a) (g : Lo R y b) (hle : a ≤ b) : x ≤ y :=
  (h.raise hle).bound.trans g.bound
theorem lt (h : Hi R x a) (g : Lo R y b) (hle : a < b) : x < y :=
  lt_of_le_of_lt h.bound ((zpow_lt_zpow_right₀ (r1 R) hle).trans_le g.bound)

theorem add (h : Hi R x a) (g : Hi R y b) : Hi R (x+y) (max a b+1) := by
  refine ⟨add_nonneg h.nn g.nn,?_⟩
  refine (add_le_add (h.raise (le_max_left a b)).bound (g.raise (le_max_right a b)).bound).trans ?_
  rw [← two_mul,zpow_add₀ (r0 R).ne',zpow_one,mul_comm]
  exact mul_le_mul_of_nonneg_left (r2 R) (zpow_pos (r0 R) _).le

theorem mul (h : Hi R x a) (g : Hi R y b) : Hi R (x*y) (a+b) := by
  refine ⟨mul_nonneg h.nn g.nn,?_⟩
  rw [zpow_add₀ (r0 R).ne']
  exact mul_le_mul h.bound g.bound g.nn (zpow_pos (r0 R) _).le

omit large in
theorem pow (h : Hi R x a) (t : ℕ) : Hi R (x^t) (a*t) := by
  refine ⟨pow_nonneg h.nn _,?_⟩
  rw [zpow_mul,zpow_natCast]
  exact pow_le_pow_left₀ h.nn h.bound _

theorem div (h : Hi R x a) (g : Lo R y b) : Hi R (x/y) (a-b) := by
  refine ⟨div_nonneg h.nn g.nn,?_⟩
  rw [zpow_sub₀ (r0 R).ne']
  exact (div_le_div_of_nonneg_right h.bound g.nn).trans
    (div_le_div_of_nonneg_left (zpow_pos (r0 R) _).le (zpow_pos (r0 R) _) g.bound)

end Hi
end Powers
end Response.SATGraph
