module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Scale summation for `eq:series` and `eq:major`

The function D is defined in `eq:D`. The eighth roots
in the bound and in the geometric ratio are three successive square roots.
-/

open Real Filter
open scoped Topology

namespace Scales

noncomputable section

def D (v : ℝ) : ℝ :=
  if log v < 32 then 1 else min 1 ((8 * log (log v) + 17) / log v)

/-- Monotonicity across the cutoff and throughout the logarithmic range. -/
theorem D_antitone {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : D v ≤ D u := by
  have hh := log_le_log hu huv
  by_cases h : log u < 32
  · rw [D, D, ite_eq_left h]
    split
    · exact le_rfl
    · exact min_le_left _ _
  have h₁ : ¬ log v < 32 := by linarith
  rw [D, D, ite_eq_right h, ite_eq_right h₁]
  apply min_le_min le_rfl
  have hx : 0 < log u := by linarith
  have hy : 0 < log v := hx.trans_le hh
  have ha := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at ha
  rw [div_le_div_iff₀ hy hx]
  nlinarith [mul_nonneg (log_nonneg (show 1 ≤ log u by linarith)) (sub_nonneg.mpr hh)]

/-- Use the logarithm at the square root to majorize the explicit numerator. -/
theorem D_tail {v : ℝ} (h : 32 ≤ log v) : D v ≤ 25 / √(log v) := by
  rw [D, ite_eq_right (not_lt.mpr h)]
  refine (min_le_right _ _).trans ?_
  have hx : 0 < log v := by linarith
  have hl := log_le_sub_one_of_pos (sqrt_pos_of_pos hx)
  rw [log_sqrt hx.le] at hl
  have hn : 8 * log (log v) + 17 ≤ 25 * √(log v) := by
    linarith [Real.one_le_sqrt.mpr (show 1 ≤ log v by linarith)]
  calc
    _ ≤ (25 * √(log v)) / log v := div_le_div_of_nonneg_right hn hx.le
    _ = _ := by rw [mul_div_assoc, Real.sqrt_div_self, div_eq_mul_inv]

def eighth (x : ℝ) := √(√(√x))

theorem ratio_lt_one {ρ : ℝ} (hρ : 0 < ρ) (hu : ρ < 1) : eighth ρ < 1 := by
  simpa only [eighth, sqrt_one] using sqrt_lt_sqrt (by positivity)
    (sqrt_lt_sqrt (by positivity) (sqrt_lt_sqrt hρ.le hu))

private theorem eighth_mul {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    eighth (x*y) = eighth x * eighth y := by
  rw [eighth, eighth, eighth, sqrt_mul hx, sqrt_mul (sqrt_nonneg _),
    sqrt_mul (sqrt_nonneg _)]

private theorem eighth_pow {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) :
    eighth (ρ^j) = eighth ρ ^ j := by
  induction j with
  | zero => simp [eighth]
  | succ j ih => rw [pow_succ, eighth_mul (by positivity), ih, pow_succ]

/-- The only growth input at depth j is (log v)² ρ^j ≥ C.
This formulation also permits a larger actual Gaussian strength v. -/
theorem geometric {v ρ C : ℝ} {j : ℕ} (hρ : 0 < ρ) (hc : 0 < C)
    (hv : 32 ≤ log v) (hg : C ≤ (log v)^2 * ρ^j) :
    √(2 * D v) ≤ √50 / eighth C * eighth ρ ^ j := by
  have hx : 0 < log v := by linarith
  have h₁ : eighth C ≤ eighth ((log v)^2 * ρ^j) :=
    sqrt_le_sqrt (sqrt_le_sqrt (sqrt_le_sqrt hg))
  rw [eighth_mul (sq_nonneg _), eighth_pow hρ j,
    show eighth ((log v)^2) = √(√(log v)) by unfold eighth; rw [sqrt_sq hx.le]] at h₁
  have hc' : 0 < eighth C := by unfold eighth; positivity
  calc
    _ ≤ √(50 / √(log v)) := by
      apply sqrt_le_sqrt
      rw [show (50 : ℝ) = 2 * 25 by norm_num, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (D_tail hv) (by norm_num)
    _ = √50 / √(√(log v)) := sqrt_div (by norm_num) _
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hc']
      exact (mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg 50)).trans_eq (by ring)

/-- The summand in `eq:series`, with N_j replaced by its lower bound. -/
def term (β d ρ : ℝ) (j : ℕ) : ℝ :=
  √(2 * D (β / 4 * exp (d * log 2 / ρ^j)))

def bound (β d ρ : ℝ) : ℝ :=
  √50 / eighth (log (β / 4) * (d * log 2)) / (1 - eighth ρ)

theorem term_majorant {β d ρ : ℝ} (hb : 0 < β) (hB : 32 ≤ log (β / 4))
    (hd : 0 < d) (hρ : 0 < ρ) (j : ℕ) :
    term β d ρ j ≤ √50 / eighth (log (β / 4) * (d * log 2)) * eighth ρ ^ j := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₀ : 0 < log (β / 4) := by linarith
  have hj : 0 < ρ^j := by positivity
  apply geometric hρ (by positivity)
  · rw [log_mul (by positivity) (by positivity), log_exp]
    exact hB.trans (le_add_of_nonneg_right (by positivity))
  · rw [log_mul (by positivity) (by positivity), log_exp]
    have h₁ : 0 < d * log 2 / ρ^j := by positivity
    calc
      _ = log (β / 4) * (d * log 2 / ρ^j) * ρ^j := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        rw [sq]
        exact mul_le_mul (le_add_of_nonneg_right h₁.le)
          (le_add_of_nonneg_left h₀.le) h₁.le (by positivity)) hj.le

/-- `eq:series` and `eq:major`, with convergence of the infinite sum proved
before using its value. -/
theorem series {β d ρ : ℝ} (hb : 0 < β) (hB : 32 ≤ log (β / 4))
    (hd : 0 < d) (hρ : 0 < ρ) (hu : ρ < 1) :
    Summable (term β d ρ) ∧ (∑' j, term β d ρ j) ≤ bound β d ρ := by
  let a := √50 / eighth (log (β / 4) * (d * log 2))
  have h₀ : 0 ≤ eighth ρ := sqrt_nonneg _
  have h₁ := ratio_lt_one hρ hu
  have hg := summable_geometric_of_lt_one h₀ h₁
  have hm := term_majorant hb hB hd hρ
  have ht := Summable.of_nonneg_of_le (fun j => show 0 ≤ term β d ρ j from sqrt_nonneg _)
    hm (hg.mul_left a)
  refine ⟨ht, (ht.tsum_le_tsum hm (hg.mul_left a)).trans_eq ?_⟩
  rw [hg.tsum_mul_left, tsum_geometric_of_lt_one h₀ h₁, ← div_eq_mul_inv]
  rfl

theorem bound_tendsto {d : ℝ} (hd : 0 < d) (ρ : ℝ) :
    Tendsto (fun β => bound β d ρ) atTop (𝓝 0) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hb : Tendsto (fun β : ℝ => log (β / 4)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  have hc := hb.atTop_mul_const (mul_pos hd h₂)
  have he : Tendsto (fun β : ℝ => eighth (log (β / 4) * (d * log 2))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp hc))
  have ha := (tendsto_const_nhds (x := √50)).div_atTop he
  simpa only [bound, zero_div] using ha.div_const (1 - eighth ρ)

/-- Low-temperature limit, uniformly in volume. -/
theorem series_tendsto {d ρ : ℝ} (hd : 0 < d) (hρ : 0 < ρ) (hu : ρ < 1) :
    Tendsto (fun β => ∑' j, term β d ρ j) atTop (𝓝 0) := by
  have hb : Tendsto (fun β : ℝ => log (β / 4)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (bound_tendsto hd ρ)
    (Eventually.of_forall fun β => tsum_nonneg (fun j => sqrt_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hb.eventually (eventually_ge_atTop 32)]
    with β hβ hB
  exact (series hβ hB hd hρ hu).2

/-- Possible child sizes in a partition into b parts differing by at most one. -/
def Child (N b m : ℕ) : Prop :=
  m = N / b ∨ (m = N / b + 1 ∧ N % b ≠ 0)

/-- For every number b of parts the largest possible child already
satisfies m √b ≤ N. The rounding error uses integrality of N. -/
theorem rounded {N b m : ℕ} (hb : 1 ≤ b) (hn : b ≤ N) (hm : Child N b m) :
    0 < m ∧ (N : ℝ) ≤ 2 * b * m ∧ (m : ℝ) * √(b : ℝ) ≤ N := by
  have hlo : N < (m + 1) * b := by
    rw [← Nat.div_lt_iff_lt_mul hb]
    unfold Child at hm
    omega
  have hhi : m * b + 1 ≤ N + b := by
    have he := Nat.mod_add_div N b
    rcases hm with h | ⟨h, hr⟩
    · rw [h, mul_comm]
      omega
    · rw [h, add_mul, one_mul, mul_comm (N/b) b]
      omega
  have h₀ : 0 < m := by
    by_contra! he
    simp [show m = 0 by omega] at hlo
    omega
  have hx : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hs := Real.one_le_sqrt.mpr hx
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ b by positivity)
  have ht : (1 : ℝ) ≤ m := by exact_mod_cast h₀
  refine ⟨h₀, ?_, ?_⟩
  · have hl : (N : ℝ) < (m + 1 : ℝ) * b := by exact_mod_cast hlo
    nlinarith [mul_le_mul_of_nonneg_right ht (show (0 : ℝ) ≤ b by positivity)]
  · by_cases h : m = 1
    · have hu : (b : ℝ) ≤ N := by exact_mod_cast hn
      rw [h, Nat.cast_one, one_mul]
      nlinarith
    have hh : (m : ℝ) * b + 1 ≤ (N : ℝ) + b := by exact_mod_cast hhi
    have h₂ : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have hge : 0 ≤ ((m : ℝ) - 1) * √(b : ℝ) - 1 := by nlinarith
    have hz := mul_nonneg (sub_nonneg.mpr hs) hge
    nlinarith [congrArg (fun t : ℝ => (m : ℝ) * t) hsq]

theorem branches {N : ℕ} {d : ℝ} (hn : 2 ≤ N) (hd : 0 < d) (hu : d ≤ 1) :
    2 ≤ ⌈(N : ℝ) ^ d⌉₊ ∧ ⌈(N : ℝ) ^ d⌉₊ ≤ N := by
  have hx : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  refine ⟨?_, Nat.ceil_le.mpr ?_⟩
  · have h : (1 : ℝ) < ⌈(N : ℝ) ^ d⌉₊ :=
      (one_lt_rpow hx hd).trans_le (Nat.le_ceil _)
    exact_mod_cast h
  · simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le hu

/-- Both inequalities of `eq:length`. -/
theorem child_bounds {N m : ℕ} {d : ℝ} (hn : 2 ≤ N) (hd : 0 < d) (hu : d ≤ 1)
    (hm : Child N ⌈(N : ℝ) ^ d⌉₊ m) :
    0 < m ∧ (N : ℝ) ^ (1-d) / 4 ≤ m ∧ (m : ℝ) ≤ (N : ℝ) ^ (1-d/2) := by
  let b := ⌈(N : ℝ) ^ d⌉₊
  obtain ⟨hb, hbn⟩ := branches hn hd hu
  obtain ⟨h₀, h₁, h₂⟩ := rounded (by omega) hbn hm
  have hx : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans hx
  have hlt : (b : ℝ) < (N : ℝ)^d + 1 := Nat.ceil_lt_add_one (by positivity)
  have hle : (b : ℝ) ≤ 2 * (N : ℝ)^d := by linarith [one_lt_rpow hx hd]
  refine ⟨h₀, ?_, ?_⟩
  · rw [rpow_sub hp, rpow_one, div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ m by positivity)]
  · rw [rpow_sub hp, rpow_one, le_div_iff₀ (by positivity)]
    have hs : (N : ℝ)^(d/2) ≤ √(b : ℝ) := by
      have hr := sqrt_le_sqrt (Nat.le_ceil ((N : ℝ)^d))
      rwa [sqrt_eq_rpow ((N : ℝ)^d), ← rpow_mul hp.le,
        show d * (1 / 2) = d / 2 by ring] at hr
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans h₂

/-- The rectangular pair amplitude after removing a common variance
floor is at least the strength used in `eq:lossbound`. -/
theorem strength {N a b : ℕ} {β d σ : ℝ} (hn : 2 ≤ N)
    (hb : 0 < β) (hd : 0 < d) (hu : d ≤ 1) (hs : 2*d = 1-σ)
    (ha : Child N ⌈(N : ℝ) ^ d⌉₊ a) (hc : Child N ⌈(N : ℝ) ^ d⌉₊ b) :
    β / 4 * (N : ℝ)^d ≤ β * (N : ℝ)^(-σ) * √((a : ℝ) * b) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx : (N : ℝ)^(-σ) * (N : ℝ)^(1-d) = (N : ℝ)^d := by
    rw [← rpow_add hp, show -σ + (1-d) = d by linarith]
  have hl := (child_bounds hn hd hu ha).2.1
  have hr := (child_bounds hn hd hu hc).2.1
  have ht : (N : ℝ)^(1-d) / 4 ≤ √((a : ℝ) * b) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul hl hr (by positivity) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ β * (N : ℝ)^(-σ)))
  rw [← hx]
  exact le_of_eq (by ring)

/-- Accumulating the upper child bound along a finite path,
numbered from the smallest nonsingleton. -/
theorem log_path {n : ℕ} {N : ℕ → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hn : ∀ j < n, 2 ≤ N j)
    (hstep : ∀ j, j + 1 < n → (N j : ℝ) ≤ (N (j+1) : ℝ) ^ ρ) :
    ∀ j < n, log 2 / ρ^j ≤ log (N j) := by
  intro j hj
  induction j with
  | zero =>
    rw [pow_zero, div_one]
    exact log_le_log (by norm_num) (by exact_mod_cast hn 0 hj)
  | succ j ih =>
    have hm (i : ℕ) (hi : i < n) : (0 : ℝ) < N i := by
      exact_mod_cast (show 0 < N i by have := hn i hi; omega)
    have hs := log_le_log (hm j (by omega)) (hstep j hj)
    rw [log_rpow (hm _ hj)] at hs
    rw [pow_succ, ← div_div]
    exact (div_le_iff₀ hρ).mpr ((ih (by omega)).trans (hs.trans_eq (mul_comm _ _)))

/-- The same scalar series works for every finite path and for any
larger actual fields, with no comparison of joint laws required. -/
theorem path_series {n : ℕ} {N : ℕ → ℕ} {v : ℕ → ℝ} {β d ρ : ℝ}
    (hb : 0 < β) (hB : 32 ≤ log (β / 4)) (hd : 0 < d)
    (hρ : 0 < ρ) (hu : ρ < 1) (hn : ∀ j < n, 2 ≤ N j)
    (hstep : ∀ j, j + 1 < n → (N j : ℝ) ≤ (N (j+1) : ℝ)^ρ)
    (hv : ∀ j < n, β / 4 * (N j : ℝ)^d ≤ v j) :
    (∑ j ∈ Finset.range n, √(2 * D (v j))) ≤ ∑' j, term β d ρ j := by
  have ht := (series hb hB hd hρ hu).1
  refine le_trans ?_ (ht.sum_le_tsum (Finset.range n) (fun _ _ => sqrt_nonneg _))
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hp : (0 : ℝ) < N j := by
    exact_mod_cast (show 0 < N j by have := hn j hj'; omega)
  unfold term
  refine sqrt_le_sqrt (mul_le_mul_of_nonneg_left (D_antitone (by positivity) ?_)
    (by norm_num))
  refine le_trans ?_ (hv j hj')
  rw [rpow_def_of_pos hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp, mul_div_assoc, mul_comm (log (N j))]
  exact mul_le_mul_of_nonneg_left (log_path hρ hn hstep j hj') hd.le

/-- Explicit uniform quantifiers. The temperature threshold is chosen
before the length and child sizes of the path. The empty path is allowed. -/
theorem uniform_paths {d ε : ℝ} (hd : 0 < d) (hu : d ≤ 1) (he : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (n : ℕ) (N : ℕ → ℕ),
      (∀ j < n, 2 ≤ N j) →
      (∀ j, j + 1 < n → Child (N (j+1)) ⌈(N (j+1) : ℝ)^d⌉₊ (N j)) →
      (∑ j ∈ Finset.range n, √(2 * D (β / 4 * (N j : ℝ)^d))) < ε := by
  have hρ : 0 < 1 - d/2 := by linarith
  have hρ' : 1 - d/2 < 1 := by linarith
  have hB : Tendsto (fun β : ℝ => log (β / 4)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  have hs := (series_tendsto hd hρ hρ').eventually (gt_mem_nhds he)
  apply eventually_atTop.1
  filter_upwards [eventually_gt_atTop (0 : ℝ), hB.eventually (eventually_ge_atTop 32), hs]
    with β hβ hlog hsum
  intro n N hn hc
  have hstep (j : ℕ) (hj : j + 1 < n) :=
    (child_bounds (hn _ hj) hd hu (hc j hj)).2.2
  exact lt_of_le_of_lt
    (path_series (v := fun j => β / 4 * (N j : ℝ)^d) hβ hlog hd hρ hρ' hn hstep
      (fun _ _ => le_rfl)) hsum

end

end Scales
