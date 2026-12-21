module

public import ERRequestTail
@[expose] public section

/-! Pair counts for the fixed reporting window. Physical holes come in pairs. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

def hiddenPairs (_ i : ℕ) := ⌊(host i:ℝ)^(9/10:ℝ)⌋₊
def earlyPairs (_ i : ℕ) := ⌊(host i:ℝ)^(19/20:ℝ)⌋₊

theorem window_sizes (l i : ℕ) : hiddenPairs l i ≤ earlyPairs l i ∧
    (earlyPairs l i:ℝ) ≤ (host i:ℝ)^(19/20:ℝ) := by
  have one : 1 ≤ (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  exact ⟨Nat.floor_mono (rpow_le_rpow_of_exponent_le one (by norm_num : (9/10:ℝ) ≤ 19/20)),
    Nat.floor_le (by positivity)⟩

theorem hidden_pos (l i : ℕ) : 0 < hiddenPairs l i :=
  Nat.floor_pos.mpr (one_le_rpow (by exact_mod_cast NeZero.pos (host i)) (by norm_num))

variable {d : ℝ} (hd : 0 < d)
include hd

theorem reserve_ratio (l i : ℕ) :
    √(M d l i:ℝ) / hiddenPairs l i ≤ (2*√d) * ((host i:ℝ)^(2/5:ℝ))⁻¹ := by
  let x := (host i:ℝ)
  have pos : 0 < x := by unfold x; exact_mod_cast NeZero.pos (host i)
  have p : 0 < (hiddenPairs l i:ℝ) := by exact_mod_cast hidden_pos l i
  have low : 1 ≤ (hiddenPairs l i:ℝ) := by exact_mod_cast hidden_pos l i
  have floor : x^(9/10:ℝ) < (hiddenPairs l i:ℝ) + 1 := Nat.lt_floor_add_one _
  have bound : 2*(M d l i:ℝ) ≤ d*x :=
    (div_le_iff₀ pos).mp (sub_nonneg.mp (size_bounds hd l i).1)
  have sq : √(M d l i:ℝ) ≤ √d * x^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow,← sqrt_mul hd.le]
    apply Real.sqrt_le_sqrt
    linarith
  rw [← div_eq_mul_inv,div_le_div_iff₀ p (by positivity)]
  refine (mul_le_mul_of_nonneg_right sq (by positivity)).trans ?_
  rw [mul_assoc,← Real.rpow_add pos,show (1/2:ℝ)+2/5 = 9/10 by norm_num]
  nlinarith only [mul_le_mul_of_nonneg_left (show x^(9/10:ℝ) ≤ 2*hiddenPairs l i by linarith)
    (Real.sqrt_nonneg d)]

theorem physical_cushion : Cushion hiddenPairs d := by
  refine Eventually.of_forall fun l => ⟨?_,?_⟩
  · have small : Small d (fun _ => l) (hiddenPairs l) :=
      reserve_small_of_blocks hd (by norm_num : (1/2:ℝ) ≤ 9/10) (by norm_num)
        (Eventually.of_forall fun _ => Nat.floor_le (by positivity))
        ((eventually_ge_atTop (B l ^ 2)).mono fun _ h => by unfold host; omega)
    filter_upwards [enough_macros hd small] with i hi
    have low := (start_bounds (h:=hiddenPairs l i) (B_pos l)).1
    exact ⟨hidden_pos l i, (Nat.le_add_right _ _).trans
      (low.trans (Nat.mul_le_mul_right (B l) hi))⟩
  have large : Tendsto (fun i => (host i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (show Tendsto host atTop atTop from
      tendsto_atTop.2 fun j => (eventually_ge_atTop j).mono (fun i h => by unfold host; omega))
  have lim := (tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/5)).comp large)).const_mul (2*√d)
  rw [mul_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => by dsimp; positivity) (reserve_ratio hd l)

#print axioms physical_cushion
end Response.ERLower.Macro
