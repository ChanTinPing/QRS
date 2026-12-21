module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

def ratio (x : ℝ) := x^2 / (x^2 - x + 1)
def centre (x : ℝ) := 2 * log x / log (ratio x) + 1/2
def locator (k : ℕ) : ℕ := ⌈centre (↑(k-1 : ℕ))⌉₊

theorem gap {x : ℝ} (hx : 2 ≤ x) : centre x + 1 ≤ centre (x+1) := by
  have h : 0 < x := by linarith
  have h1 : 0 < x^2 - x + 1 := by nlinarith
  have h2 : 0 < (x+1)^2 - (x+1) + 1 := by nlinarith
  have ha : 1 < ratio x := (one_lt_div h1).mpr (by linarith)
  have hb : 1 < ratio (x+1) := (one_lt_div h2).mpr (by linarith)
  have hc : ratio (x+1) ≤ ratio x := by
    unfold ratio
    rw [div_le_div_iff₀ h2 h1]
    nlinarith
  have hd := log_le_sub_one_of_pos (show 0 < x / (x+1) by positivity)
  rw [log_div h.ne' (by positivity)] at hd
  have he : ratio x - 1 ≤ 2 * (1 - x/(x+1)) := by
    unfold ratio
    have hn : 0 < x * (x - 1) + 1 := by nlinarith
    field_simp
    nlinarith
  have hf := log_le_sub_one_of_pos (zero_lt_one.trans ha)
  have hp := log_pos ha
  have hq := log_pos hb
  unfold centre
  calc
    _ ≤ 2 * log (x+1) / log (ratio x) + 1/2 := by
      field_simp
      linarith
    _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) (log_nonneg (by linarith))) hq
      (log_le_log (zero_lt_one.trans hb) hc)) _

theorem locator_step {k : ℕ} (hk : 3 ≤ k) : locator k < locator (k+1) := by
  have hx : 2 ≤ ((k-1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ k-1 by omega)
  have hpos : 0 ≤ centre ↑(k-1:ℕ) := by
    have hlog := log_nonneg (show 1 ≤ ((k-1:ℕ):ℝ) by linarith)
    have hratio : 0 ≤ log (ratio ↑(k-1:ℕ)) :=
      log_nonneg ((one_le_div (by nlinarith : 0 < ((k-1:ℕ):ℝ)^2 - ↑(k-1:ℕ) + 1)).mpr (by linarith))
    unfold centre
    positivity
  unfold locator
  apply Nat.lt_ceil.mpr
  rw [Nat.add_sub_cancel]
  have heq : (k:ℝ) = ↑(k-1:ℕ) + (1:ℝ) := by exact_mod_cast (show k = k-1+1 by omega)
  exact (Nat.ceil_lt_add_one hpos).trans_le (by simpa only [← heq] using gap hx)

end Response.Regular

namespace Response.Regular

theorem reached (d : ℕ) : ∃ j, 3 ≤ j ∧ d ≤ locator j := by
  refine ⟨d+3,by omega,?_⟩
  induction d with
  | zero => omega
  | succ d =>
    have h := locator_step (k := d+3) (by omega)
    rw [show d.succ + 3 = d+3+1 by omega]
    omega

noncomputable def chosen (d : ℕ) : ℕ := Nat.find (reached d)

theorem chosen_spec (d : ℕ) : 3 ≤ chosen d ∧ d ≤ locator (chosen d) := Nat.find_spec (reached d)

theorem below {d j : ℕ} (hj : 3 ≤ j) (hlt : j < chosen d) : locator j < d :=
  Nat.lt_of_not_ge fun ge => Nat.find_min (reached d) hlt ⟨hj,ge⟩

theorem chosen_large {d K : ℕ} (hd : locator K < d) : K < chosen d := by
  by_contra! le
  have aux : locator (chosen d) ≤ locator K := by
    clear hd
    induction K, le using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      exact ih.trans (locator_step ((chosen_spec d).1.trans hi)).le
  exact hd.not_ge ((chosen_spec d).2.trans aux)

end Response.Regular

