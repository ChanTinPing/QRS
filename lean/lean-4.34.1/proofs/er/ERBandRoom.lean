module

public import ERBandScale
@[expose] public section

/-! The relative error of the remaining hole counts is uniformly small. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

def tolerance (i : ℕ) := 2 / (host i:ℝ)^(3/20:ℝ)

theorem tolerance_limit : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 3/20)).comp host_top)

theorem radius_top : Tendsto radius atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp host_top

theorem tolerance_bound (l i : ℕ) :
    radius i ≤ (hiddenPairs l i:ℝ)*tolerance i := by
  have pos : 0 < (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  have low : 1 ≤ (hiddenPairs l i:ℝ) := by exact_mod_cast hidden_pos l i
  have floor : (host i:ℝ)^(9/10:ℝ) < (hiddenPairs l i:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [radius,tolerance,← mul_div_assoc,le_div_iff₀ (by positivity),← Real.rpow_add pos,
    show (3/4:ℝ)+3/20 = 9/10 by norm_num]
  linarith

theorem room_of_mass (l : ℕ) {A : Type} [Fintype A] (p : Probe.Law A)
    (hp : ∀ a, 0 < p.w a) :
    ∀ᶠ i in atTop, ∀ a, 2*radius i + 2*B l ≤ 2*hiddenPairs l i*p.w a := by
  have good : ∀ᶠ i in atTop, ∀ a, tolerance i < p.w a / 2 :=
    Filter.eventually_all.mpr fun a => tolerance_limit.eventually
      (gt_mem_nhds (half_pos (hp a)))
  filter_upwards [good,radius_top.eventually (eventually_ge_atTop (B l:ℝ))] with i hi hb
  intro a
  linarith only [hb,tolerance_bound l i,
    mul_le_mul_of_nonneg_left (hi a).le (Nat.cast_nonneg (α:=ℝ) (hiddenPairs l i))]

end Response.ERLower.Macro
