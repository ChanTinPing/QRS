module

public import ERReportNamedGuard
@[expose] public section
/-! Physical rooted pin coverage at the actual fixed-window sizes.
Using floors only costs a factor two in the lower bounds. -/
open scoped Classical Topology
open Filter Real Response.ER Response.ER.Profile Response.ER.Probe
open Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

def reportPinDepth (i : ℕ) := ⌊(host i:ℝ)^(1/2:ℝ)⌋₊

theorem reportPinDepth_pos (i : ℕ) : 0 < reportPinDepth i :=
  Nat.floor_pos.mpr (one_le_rpow (by exact_mod_cast NeZero.pos (host i)) (by norm_num))

theorem reportPinDepth_lo (i : ℕ) :
    (host i:ℝ)^(1/2:ℝ) ≤ 2*(reportPinDepth i:ℝ) := by
  have h := Nat.lt_floor_add_one ((host i:ℝ)^(1/2:ℝ))
  have k : 1 ≤ (reportPinDepth i:ℝ) := by exact_mod_cast reportPinDepth_pos i
  change _ < (reportPinDepth i:ℝ) + 1 at h
  linarith

theorem reportHoleDepth_lo (l i : ℕ) :
    (host i:ℝ)^(9/10:ℝ) ≤ 2*(hiddenPairs l i:ℝ) := by
  have h := Nat.lt_floor_add_one ((host i:ℝ)^(9/10:ℝ))
  have k : 1 ≤ (hiddenPairs l i:ℝ) := by exact_mod_cast hidden_pos l i
  change _ < (hiddenPairs l i:ℝ) + 1 at h
  linarith

/-- Applies after erasing the named root even for the degree-one row:
physical old hole count is at least hiddenPairs, not necessarily the
original 2*hiddenPairs. -/
theorem report_pin_coverage_bound {d : ℝ} (hd : 0 < d) (l i n A₀ : ℕ)
    (hn : n ≤ N d l i) :
    (2*((n*B l:ℕ):ℝ)*A₀) / ((hiddenPairs l i:ℝ)*reportPinDepth i) ≤
      (4*d*A₀) * ((host i:ℝ)^(2/5:ℝ))⁻¹ := by
  let x := (host i:ℝ)
  have hx : 0 < x := by unfold x; exact_mod_cast NeZero.pos (host i)
  have hH : 0 < (hiddenPairs l i:ℝ) := by exact_mod_cast hidden_pos l i
  have hT : 0 < (reportPinDepth i:ℝ) := by exact_mod_cast reportPinDepth_pos i
  have size : 2*((n*B l:ℕ):ℝ) ≤ d*x := by
    have h := ((div_le_iff₀ hx).mp (sub_nonneg.mp (size_bounds hd l i).1))
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hn)) (by norm_num)).trans h
  have hprod : x^(7/5:ℝ) ≤ 4*((hiddenPairs l i:ℝ)*reportPinDepth i) := by
    rw [show (7/5:ℝ)=9/10+1/2 by norm_num,Real.rpow_add hx]
    have a := mul_le_mul (reportHoleDepth_lo l i) (reportPinDepth_lo i)
      (by positivity : 0 ≤ x^(1/2:ℝ)) (by positivity : 0 ≤ 2*(hiddenPairs l i:ℝ))
    nlinarith only [a]
  rw [← div_eq_mul_inv,div_le_div_iff₀ (mul_pos hH hT) (by positivity)]
  have e : 2*((n*B l:ℕ):ℝ)*A₀*x^(2/5:ℝ) ≤ d*A₀*x^(7/5:ℝ) := by
    rw [show (7/5:ℝ)=1+2/5 by norm_num,Real.rpow_add hx,Real.rpow_one]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right size
      (Nat.cast_nonneg (α:=ℝ) A₀)) (by positivity : 0 ≤ x^(2/5:ℝ))
    nlinarith only [h]
  have hA : 0 ≤ d*(A₀:ℝ) := by positivity
  exact e.trans (by nlinarith only [mul_le_mul_of_nonneg_left hprod hA])

theorem report_pin_coverage_zero {d : ℝ} (hd : 0 < d) (l A₀ : ℕ) (n : ℕ → ℕ)
    (hn : ∀ᶠ i in atTop, n i ≤ N d l i) :
    Tendsto (fun i => (2*((n i*B l:ℕ):ℝ)*A₀) /
      ((hiddenPairs l i:ℝ)*reportPinDepth i)) atTop (𝓝 0) := by
  have up := ((tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/5)).comp host_top))).const_mul (4*d*(A₀:ℝ))
  rw [mul_zero] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
    (Eventually.of_forall fun _ => by positivity) ?_
  exact hn.mono (fun i hi => report_pin_coverage_bound hd l i (n i) A₀ hi)

theorem reportEarly_lo (l i : ℕ) :
    (host i:ℝ)^(19/20:ℝ) ≤ 2*(earlyPairs l i:ℝ) := by
  have h := Nat.lt_floor_add_one ((host i:ℝ)^(19/20:ℝ))
  have k : 1 ≤ (earlyPairs l i:ℝ) := by
    exact_mod_cast (hidden_pos l i).trans_le (window_sizes l i).1
  change _ < (earlyPairs l i:ℝ) + 1 at h
  linarith

theorem report_pin_edit_bound (l i n : ℕ) (hn : earlyPairs l i ≤ n*B l) :
    (reportPinDepth i:ℝ) / (2*((n*B l:ℕ):ℝ)) ≤ ((host i:ℝ)^(9/20:ℝ))⁻¹ := by
  let x := (host i:ℝ)
  have hx : 0 < x := by unfold x; exact_mod_cast NeZero.pos (host i)
  have hn' : 0 < ((n*B l:ℕ):ℝ) := by
    have h := (hidden_pos l i).trans_le ((window_sizes l i).1.trans hn)
    exact_mod_cast h
  have hT : (reportPinDepth i:ℝ) ≤ x^(1/2:ℝ) := Nat.floor_le (by positivity)
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hp := mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ x^(9/20:ℝ))
  rw [← Real.rpow_add hx,show (1/2:ℝ)+9/20 = 19/20 by norm_num] at hp
  exact (hp.trans (reportEarly_lo l i)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num))

theorem report_outward_scale_bound (l i n : ℕ) (hn : earlyPairs l i ≤ n*B l) :
    (hiddenPairs l i:ℝ) / ((n*B l:ℕ):ℝ) ≤ 2*((host i:ℝ)^(1/20:ℝ))⁻¹ := by
  let x := (host i:ℝ)
  have hx : 0 < x := by unfold x; exact_mod_cast NeZero.pos (host i)
  have hn' : 0 < ((n*B l:ℕ):ℝ) := by
    have h := (hidden_pos l i).trans_le ((window_sizes l i).1.trans hn)
    exact_mod_cast h
  have hH : (hiddenPairs l i:ℝ) ≤ x^(9/10:ℝ) := Nat.floor_le (by positivity)
  rw [← div_eq_mul_inv,div_le_div_iff₀ hn' (by positivity)]
  have hp := mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ x^(1/20:ℝ))
  rw [← Real.rpow_add hx,show (9/10:ℝ)+1/20 = 19/20 by norm_num] at hp
  exact (hp.trans (reportEarly_lo l i)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num))

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.report_pin_coverage_zero

#print axioms Response.ERLower.ReportFixed.report_pin_edit_bound
#print axioms Response.ERLower.ReportFixed.report_outward_scale_bound
