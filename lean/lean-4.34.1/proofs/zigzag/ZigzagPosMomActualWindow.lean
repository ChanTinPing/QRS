module

public import ZigzagPosMomSafety
public import ZigzagPosMomActual
public import ZigzagRepairNextPred
@[expose] public section

/-! With probability tending to one over the observed family, the
projected safe event controls the colouring test on the actual fibre.
The exceptional set does not depend on the chosen residual parameters. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Shadow

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem actual_window {u x b k g r : ℕ → ℕ} {δ v ε κ η ρ : ℝ}
    (a : Peak u (fun i => b i+1) δ) (h : Peak x b (1+δ))
    (hx : Tendsto (fun i => (x i:ℝ)/u i) atTop (𝓝 1))
    (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hg : Tendsto (fun i => (g i:ℝ)/b i) atTop (𝓝 0))
    (hr : OrderAt u (fun i => (r i:ℝ)+1) v)
    (lo : 1/3 < δ) (hi : δ ≤ 1/2) (hv : 0 < v) (z : ℝ)
    (kp : 0 < κ) (gap : 0 < η) (ep : 0 < ε) (low : ρ < 1)
    (t : ℝ) (ht : δ < t) (ht' : t < (1+δ)/2)
    (large : ∀ᶠ i in atTop, (u i:ℝ)-(u i:ℝ)^t ≤ x i) :
    ∀ᶠ i in atTop, ∀ G : Graph (u i), G ∉ damageBad (u i) (b i+1) v ρ →
      Actual G (x i) (b i) (k i) (g i) (r i) z κ η ((u i:ℝ)^t) ε := by
  have orig : Peak u b (1+δ) := by
    simpa only [Nat.add_sub_cancel,add_comm δ 1] using Witness.pred_peak a
  have act := safe_window a h hx hk hg hr lo hi hv z kp gap (show 0 < ε/2 by positivity) low
  have he := Cover.subtotal_rate orig (by decide : 2 ≤ 3) (le_refl 0)
  have hh := he.smaller (OrderAt.fixed orig.large zero_lt_one) orig.large
    (max_lt (by push_cast;linarith) (by norm_num))
  have dim := OrderAt.base a.large
  have size := dim.power t
  have budget := size.smaller ((OrderAt.fixed a.large (show 0 < η/2 by positivity)).mul
    (orig.amount.power (1/2))) a.large (by linarith)
  let R i := (b i:ℝ)*((u i:ℝ)^t+b i)/u i
  have small : Tendsto R atTop (𝓝 0) := by
    apply ((orig.small.mul (size.add orig.small a.large)).div dim).zero a.large
    rw [max_eq_left (by linarith : (0:ℝ) ≤ t*1)]
    linarith
  have shift := small.const_mul |z+η|
  have cost := small.const_mul 2
  rw [mul_zero] at shift cost
  filter_upwards [act,Cover.starts orig,Cover.falling orig,hh,budget,
      orig.amount.pos,h.amount.pos,large,a.large.eventually (eventually_gt_atTop 0),
      peak_geometry h,shift.eventually (gt_mem_nhds (by positivity : 0 < η/2)),
      cost.eventually (gt_mem_nhds (by positivity : 0 < ε/2*η^2))]
    with i safe geo he' hs money dp cp wide un geom bound tiny G good
  rw [← Real.sqrt_eq_rpow] at money
  refine actual_of_safe (safe G good) geo he' hs.le gap cp dp ?_ bound.le money.le tiny.le
  intro V heq
  have short : b i ≤ V.card := by rw [heq];exact geom.2.2.1.le
  refine (discard_mean V un short).trans ?_
  have diff : ((u i-V.card:ℕ):ℝ) ≤ (u i:ℝ)^t := by
    rw [Nat.cast_sub (show V.card ≤ u i by simpa using card_le_univ V),heq]
    linarith only [wide]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add diff le_rfl) (by positivity)) (by positivity)) dp.le

#print axioms actual_window

end CountGate

end Response.Zigzag.Replica.FibreRepair
