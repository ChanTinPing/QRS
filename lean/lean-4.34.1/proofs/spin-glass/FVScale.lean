module

public import Scales
@[expose] public section

/-!
# Scales for a finite-variance chain

Write t = log N and y = log β. We stop when y ≥ 2 σ t / 3.
Otherwise use children of size comparable to exp ((σ + d)t - y)
and discard close pairs at distances below exp ((1 - d)t).
The choices only use the exponent and inverse temperature.
-/
namespace FVScale
open Real Filter Scales
open scoped Topology
noncomputable section

def gap (σ : ℝ) := (1 - σ) / 32
def size (σ y t : ℝ) := exp ((σ + gap σ)*t - y)
def radius (σ t : ℝ) := exp ((1 - gap σ)*t)

structure Ready (σ τ t : ℝ) : Prop where
  one : 1 ≤ t
  lo : log 4 ≤ t / 12
  hi : log 2 ≤ gap σ * t
  tail : 32 ≤ gap σ / 2 * t
  floor : -log (τ / 4) ≤ gap σ / 2 * t

variable {σ τ t y C : ℝ}

theorem gap_pos (hu : σ < 1) : 0 < gap σ := by unfold gap; linarith

theorem ready_eventually (hu : σ < 1) (τ : ℝ) :
    ∀ᶠ t in atTop, Ready σ τ t := by
  have hd := gap_pos hu
  have h := (tendsto_id (α := ℝ)).const_mul_atTop hd
  have h' := (tendsto_id (α := ℝ)).const_mul_atTop (half_pos hd)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (12 * log 4),
    h.eventually (eventually_ge_atTop (log 2)),
    h'.eventually (eventually_ge_atTop 32),
    h'.eventually (eventually_ge_atTop (-log (τ / 4)))] with t ht hl hh ha hb
  exact ⟨ht, by linarith, hh, ha, hb⟩

theorem sizes (hs : 1/2 < σ) (hu : σ < 1) (hr : Ready σ τ t)
    (hy : 0 ≤ y) (hlarge : y ≤ 2 * σ / 3 * t) :
    1 ≤ size σ y t ∧ 2 * size σ y t ≤ radius σ t ∧ radius σ t < exp t ∧
    exp (t/12) ≤ size σ y t / 4 := by
  have ht : 0 < t := by linarith [hr.one]
  have hd := gap_pos hu
  have hl : t/6 ≤ (σ + gap σ)*t - y := by
    nlinarith [mul_pos hd ht, mul_lt_mul_of_pos_right hs ht]
  have hq : σ + gap σ + gap σ ≤ 1 - gap σ := by unfold gap; linarith
  unfold size radius
  refine ⟨one_le_exp_iff.mpr (by linarith), ?_, exp_lt_exp.mpr (by nlinarith), ?_⟩
  · conv_lhs => lhs; rw [← exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [← exp_add, exp_le_exp]
    linarith [hr.hi, mul_le_mul_of_nonneg_right hq ht.le]
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    conv_lhs => rhs; rw [← exp_log (by norm_num : (0 : ℝ) < 4)]
    rw [← exp_add, exp_le_exp]
    linarith [hr.lo]

theorem child_size {n b u : ℕ} {x : ℝ} (hx : 1 ≤ x) (hxn : x ≤ n)
    (hn : 0 < n) (hb : b = ⌈(n : ℝ) / x⌉₊) (hc : Child n b u) :
    0 < b ∧ b ≤ n ∧ 0 < u ∧ x/4 ≤ u ∧ (u : ℝ) ≤ 2*x := by
  have hx' : 0 < x := by linarith
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ : 0 < b := by rw [hb]; exact Nat.ceil_pos.mpr (by positivity)
  have h₂ : b ≤ n := by
    rw [hb]
    exact Nat.ceil_le.mpr (div_le_self hn'.le hx)
  have h₃ := rounded h₁ h₂ hc
  have hb' : 0 < (b : ℝ) := by exact_mod_cast h₁
  have hu' : 0 < (u : ℝ) := by exact_mod_cast h₃.1
  have h₄ : (n : ℝ) ≤ b*x := (div_le_iff₀ hx').mp (hb ▸ Nat.le_ceil _)
  have h₅ : (b : ℝ) * x ≤ 2*n := by
    have hh : (b : ℝ) < (n : ℝ)/x + 1 := hb ▸ Nat.ceil_lt_add_one (by positivity)
    have hh' := mul_lt_mul_of_pos_right hh hx'
    rw [add_mul, div_mul_cancel₀ _ hx'.ne', one_mul] at hh'
    linarith
  refine ⟨h₁, h₂, h₃.1, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hb'
    linarith [h₃.2.1]
  · have h₆ : b * u ≤ n + b := by
      rcases hc with h | ⟨h, _⟩
      · rw [h]
        exact (Nat.mul_div_le n b).trans (Nat.le_add_right n b)
      · rw [h, Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_right (Nat.mul_div_le n b) _
    have hh : (b : ℝ) * u ≤ n + (b : ℝ) := by exact_mod_cast h₆
    apply le_of_mul_le_mul_left _ hb'
    nlinarith [mul_le_mul_of_nonneg_left hx hb'.le]

theorem log_child (hs : 1/2 < σ) (hu : σ < 1) (hr : Ready σ τ t)
    (hy : 0 ≤ y) (hlarge : y ≤ 2 * σ / 3 * t)
    {u : ℝ} (hl : size σ y t / 4 ≤ u) (hh : u ≤ 2 * size σ y t) :
    t / 12 ≤ log u ∧ log u ≤ (1 - gap σ) * t := by
  obtain ⟨_, h₁, _, h₂⟩ := sizes hs hu hr hy hlarge
  have hp := (exp_pos _).trans_le (h₂.trans hl)
  exact ⟨(le_log_iff_exp_le hp).mpr (h₂.trans hl),
    (log_le_iff_le_exp hp).mpr (hh.trans h₁)⟩

end
end FVScale
