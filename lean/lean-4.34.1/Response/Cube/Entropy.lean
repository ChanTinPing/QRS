module

public import Response.Cube.Sampling
public import Response.Cube.Trials
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section

noncomputable section
open Filter
namespace Response.Cube

theorem entropy_term {d t : ℕ} {a : ℝ} (hd : 0 < (d:ℝ))
    (ha : ((t:ℝ)+2)*Real.log d ≤ a) :
    (d.choose t : ℝ) * Real.exp (-a) ≤ 1 / (d:ℝ)^2 := by
  have h1 : (d.choose t : ℝ) ≤ (d:ℝ)^t := by exact_mod_cast Nat.choose_le_pow d t
  have h2 : (d:ℝ)^t * (d:ℝ)^2 ≤ Real.exp a := by
    apply le_trans _ (Real.exp_le_exp.mpr ha)
    rw [add_mul, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hd,
      two_mul, Real.exp_add, Real.exp_log hd,sq]
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2

theorem entropy_bound {d t L : ℕ} {τ b μ : ℝ} (hd : 0 < (d:ℝ))
    (hμ : (2:ℝ)^d ≤ μ)
    (h1 : ((t:ℝ)+2)*Real.log d ≤ L*((τ*b)^2/2))
    (h2 : ((t:ℝ)+2)*Real.log d ≤ (2*Real.log 2-1)*L*τ^2) :
    (d:ℝ)/μ * ((2:ℝ)^d * d.choose t * tail L τ b) ≤ 2 / (d:ℝ) := by
  have hp : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have u : (d.choose t : ℝ) * tail L τ b ≤ 2 / (d:ℝ)^2 := by
    have a := entropy_term hd h1
    have c := entropy_term hd h2
    unfold tail
    rw [mul_add,neg_mul,neg_mul,neg_mul]
    exact (add_le_add a c).trans_eq (by ring)
  calc
    _ = (d:ℝ)/μ * (2:ℝ)^d * (d.choose t * tail L τ b) := by ring
    _ ≤ (d:ℝ) * (2 / (d:ℝ)^2) := by
      apply mul_le_mul _ u (by unfold tail; positivity) hd.le
      rw [div_mul_eq_mul_div,div_le_iff₀ hp]
      exact mul_le_mul_of_nonneg_left hμ hd.le
    _ = _ := by field_simp

theorem diagonal_bound {d : ℕ} {μ : ℝ} (hd : 4 ≤ d) (hμ : (2:ℝ)^d ≤ μ) :
    4 * edges d / μ^2 ≤ 2 / (d:ℝ) := by
  have hp : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have ht : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h : d^2 ≤ 2^d := by
    clear hμ ht hp
    induction d,hd using Nat.le_induction with
    | base => norm_num
    | succ d hd ih =>
      rw [pow_succ 2 d]
      nlinarith
  have h' : (d:ℝ)^2 ≤ (2:ℝ)^d := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) ht]
  calc
    _ = 2 * ((2:ℝ)^d * d^2) := by
      linear_combination 2 * (d:ℝ) * edges_eq d
    _ ≤ 2 * (μ*μ) := mul_le_mul_of_nonneg_left
      (mul_le_mul hμ (h'.trans hμ) (by positivity) hp.le) (by norm_num)
    _ = _ := by ring

theorem entropy_limits (t L : ℕ → ℕ) (τ b μ : ℕ → ℝ)
    (hμ : ∀ᶠ d : ℕ in atTop, (2:ℝ)^d ≤ μ d)
    (h1 : ∀ᶠ d in atTop, ((t d:ℝ)+2)*Real.log d ≤ L d*((τ d*b d)^2/2))
    (h2 : ∀ᶠ d in atTop, ((t d:ℝ)+2)*Real.log d ≤ (2*Real.log 2-1)*L d*τ d^2) :
    Tendsto (fun d => 4 * edges d / (μ d)^2) atTop (nhds 0) ∧
    Tendsto (fun d : ℕ => (d:ℝ)/μ d * ((2:ℝ)^d * d.choose (t d) * tail (L d) (τ d) (b d)))
      atTop (nhds 0) := by
  have h : Tendsto (fun d : ℕ => (2:ℝ) / d) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · filter_upwards with d
      unfold edges
      positivity
    · filter_upwards [eventually_ge_atTop 4,hμ] with d hd he
      exact diagonal_bound hd he
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · filter_upwards [hμ] with d he
      have : 0 < μ d := lt_of_lt_of_le (by positivity) he
      unfold tail
      positivity
    · filter_upwards [eventually_gt_atTop 0,hμ,h1,h2] with d hd he ha hb
      exact entropy_bound (by exact_mod_cast hd) he ha hb

end Response.Cube
