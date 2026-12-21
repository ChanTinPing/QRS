module

public import ERMixRead
public import ERMixHighSelf
public import ERMixInterior
@[expose] public section

/-! Baseline edge and degree estimates. All prices below are
per colour before averaging over the k colours. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)

def rate (k : ℕ) (d : ℝ) := d / k / 2
def baseline (d : ℝ) := d/2 * edgeBase G

include w
theorem rate_window :
    log k - log k/k ≤ rate k d ∧ rate k d ≤ log k := by
  have b := w.lo
  rw [rate]
  exact ⟨by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ w.kp]
    rw [mul_right_comm,sub_mul,div_mul_cancel₀ _ w.kp.ne']
    linarith,(div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by linarith [Low.rate w])⟩

theorem rate_min : 0.9 * log k ≤ rate k d := by
  unfold rate
  linarith [Low.rate_floor w,w.Lpos]

theorem rate_pos : 0 < rate k d := div_pos (div_pos w.pos w.kp) (by norm_num)

theorem base_log (x y : G.D × G.X) : bareDot G x y ≤ -log (1-bareDot G x y) ∧
    -log (1-bareDot G x y) ≤ bareDot G x y * (1+2/(k:ℝ)) := by
  obtain ⟨lo,hi⟩ := bare_unit G w.hk x y
  have u := inv_lt w.hk
  have p := sub_pos.mpr (hi.trans_lt u)
  refine ⟨by linarith only [Real.log_le_sub_one_of_pos p],?_⟩
  have a : 1/(1-bareDot G x y) ≤ 1 + 2/(k:ℝ) := by
    rw [div_le_iff₀ p]
    have v : 1/(k:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith [w.huge])
    simp only [div_eq_mul_inv] at hi v ⊢
    nlinarith [mul_nonneg lo (sub_nonneg.mpr v)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a lo)
  rw [show bareDot G x y * (1/(1-bareDot G x y)) = (1-bareDot G x y)⁻¹-1 by field_simp; ring]
  linarith only [one_sub_inv_le_log_of_pos p]

theorem baseline_interval :
    rate k d * r G ^ 2 ≤ baseline G d ∧
      baseline G d ≤ rate k d * r G ^ 2 + 2 * (log k/k) := by
  have low : pair G (fun x y => bareDot G x y) ≤ edgeBase G :=
    Probe.mono _ fun x => Probe.mono _ fun y => (base_log G w x y).1
  have hi : edgeBase G ≤ pair G (fun x y => bareDot G x y * (1+2/(k:ℝ))) :=
    Probe.mono _ fun x => Probe.mono _ fun y => (base_log G w x y).2
  have e : d/2 * ((k:ℝ) * (avg G.joint (p G) * avg G.joint (p G))) =
      rate k d * r G ^ 2 := by
    have kp := w.kp
    unfold rate r
    field_simp
  unfold baseline
  simp only [pair,bareDot,Probe.scale,avg_right] at low hi
  refine ⟨e ▸ mul_le_mul_of_nonneg_left low (half_pos w.pos).le,?_⟩
  refine (mul_le_mul_of_nonneg_left hi (half_pos w.pos).le).trans ?_
  rw [←mul_assoc,e,mul_add,mul_one]
  have b := r_unit G w.hk
  have q := (mul_le_of_le_one_right (rate_pos w).le
    (show r G ^ 2 ≤ 1 by nlinarith [b.1,b.2])).trans (rate_window w).2
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_right q (show 0 ≤ 2/(k:ℝ) by positivity)).trans_eq (by ring)

#print axioms baseline_interval
end Response.ERLower.Mixed
