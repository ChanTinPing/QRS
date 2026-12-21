module

public import ERTariffLimit
public import ERStitchFee
@[expose] public section

/-! A common scale at which the depth, reserve and stock errors
satisfy the uniform row estimate. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

def clipScale (i : ℕ) := (host i:ℝ)^(1/20:ℝ)

theorem clip_top : Tendsto clipScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).comp host_top

theorem clip_pow (i : ℕ) : clipScale i ^ 20 = (host i:ℝ) := by
  rw [clipScale,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem clip_depth (l i : ℕ) : clipScale i ^ 10 ≤ 2*(depths i:ℝ) := by
  have one : 1 ≤ (depths i:ℝ) := by exact_mod_cast (depth_bounds l i).1
  have lt : (host i:ℝ)^(1/2:ℝ) < (depths i:ℝ)+1 := Nat.lt_floor_add_one _
  rw [clipScale,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num
  linarith only [one,lt]

theorem clip_tol {i : ℕ} (hi : 1 ≤ clipScale i) : tolerance i ≤ 2*(clipScale i)⁻¹ := by
  have h : clipScale i ^ 3 = (host i:ℝ)^(3/20:ℝ) := by
    rw [clipScale,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  rw [tolerance,← h,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith)
    (le_self_pow₀ hi (by decide))

abbrev reserveSlots (l i : ℕ) := 2*(hiddenPairs l i+B l)

theorem clip_reserve (l i : ℕ) : clipScale i ^ 18 ≤ (reserveSlots l i:ℝ) := by
  have lt : (host i:ℝ)^(9/10:ℝ) < (hiddenPairs l i:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : 1 ≤ (B l:ℝ) := by exact_mod_cast B_pos l
  rw [clipScale,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  unfold reserveSlots
  norm_num
  linarith [Nat.cast_nonneg (α:=ℝ) (hiddenPairs l i)]

theorem clip_cap (l : ℕ) : ∀ᶠ i in atTop, (reserveSlots l i:ℝ) ≤ clipScale i ^ 40 := by
  filter_upwards [host_top.eventually (eventually_ge_atTop (B l:ℝ)),
    host_top.eventually (eventually_ge_atTop (4:ℝ))] with i hb hi
  have h : (hiddenPairs l i:ℝ) ≤ (host i:ℝ) :=
    (Nat.floor_le (by positivity : 0 ≤ (host i:ℝ)^(9/10:ℝ))).trans
      (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
  rw [show 40 = 20*2 by decide,pow_mul,clip_pow]
  unfold reserveSlots
  push_cast
  nlinarith only [h,hb,mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (host i))]

end Response.ERLower.Macro
