module

public import ZigzagRepairNextProfile
@[expose] public section

/-! Explicit convex secants controlling both overlap ranges. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

theorem secant {a b t A B : ℝ}
    (ap : 0 ≤ a) (ab : a < b) (at' : a ≤ t) (tb : t ≤ b)
    (u : a * log a ≤ A + B * a) (v : b * log b ≤ A + B * b) :
    t * log t ≤ A + B * t := by
  let l := (b-t)/(b-a)
  let r := (t-a)/(b-a)
  have d := sub_pos.mpr ab
  have lp : 0 ≤ l := div_nonneg (sub_nonneg.mpr tb) d.le
  have rp : 0 ≤ r := div_nonneg (sub_nonneg.mpr at') d.le
  have s : l+r = 1 := by unfold l r; field_simp; ring
  have e : l*a+r*b=t := by unfold l r; field_simp; ring
  have h := convexOn_mul_log.2 (show a ∈ Set.Ici 0 from ap)
    (show b ∈ Set.Ici 0 from ap.trans ab.le) lp rp s
  simp only [smul_eq_mul,e] at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left u lp) (mul_le_mul_of_nonneg_left v rp)).trans_eq ?_)
  calc
    _ = (l+r)*A + B*(l*a+r*b) := by ring
    _ = _ := by rw [s,e,one_mul]

theorem log_half : log 0.5 ≤ -0.693 := by
  rw [show (0.5:ℝ) = (2:ℝ)⁻¹ by norm_num,log_inv]
  linarith only [log_two_gt_d9]

theorem log_cut : log (1/128) ≤ -4.85 := by
  rw [show (1/128:ℝ) = ((2:ℝ)^7)⁻¹ by norm_num,log_inv,log_pow]
  norm_num
  linarith only [log_two_gt_d9]

theorem log_tail : log 1.85 ≤ 0.62 := by
  have u := log_le_sub_one_of_pos (show (0:ℝ) < 1.85/2 by norm_num)
  rw [log_div (by norm_num) (by norm_num)] at u
  linarith only [u,log_two_lt_d9]

theorem cap_endpoint (upper : Bool) :
    (1-capShare upper) * log (1-capShare upper) ≤
      -(capSlope upper + 0.012) * capShare upper := by
  cases upper
  · have q := log_le_sub_one_of_pos (show (0:ℝ) < 2*(1-0.4) by norm_num)
    rw [log_mul (by norm_num) (by norm_num)] at q
    simp only [capShare,capSlope,Bool.false_eq_true,↓reduceIte]
    linarith only [q,log_two_gt_d9]
  · have q := log_le_sub_one_of_pos (show (0:ℝ) < 2*(1-0.16)^4 by norm_num)
    rw [log_mul (by norm_num) (by norm_num),log_pow] at q
    simp only [capShare,capSlope,↓reduceIte]
    norm_num only [Nat.cast_ofNat] at q
    linarith only [q,log_two_gt_d9]

theorem middle_secant {u t w : ℝ} (upper : Bool)
    (e : t + u = 1) (lo : 0.5 ≤ t) (hi : t ≤ 1)
    (hw : w ≤ u) (cw : w ≤ capShare upper) :
    t*log t + capSlope upper*u - 0.34*(u-w) ≤ -0.012*u := by
  have k := cap_endpoint upper
  have r : 0.5 < 1-capShare upper := by cases upper <;> norm_num [capShare]
  have s : 1-capShare upper < 1 := by cases upper <;> norm_num [capShare]
  rcases le_total (1-capShare upper) t with h|h
  · have q := secant (A:= -(capSlope upper+0.012)) (B:=capSlope upper+0.012)
      (by linarith only [r]) s h hi (by linarith only [k]) (by rw [log_one]; ring_nf; exact le_rfl)
    rw [show u = 1 - t by linarith only [e]] at hw ⊢
    linarith only [q,hw]
  · have endpt : 0.5 * log 0.5 ≤
        -(capSlope upper + 0.012-0.34) - 0.34*capShare upper +
          (capSlope upper + 0.012-0.34)*0.5 := by
      cases upper <;> norm_num only [capSlope,capShare,Bool.false_eq_true,↓reduceIte] <;>
        linarith only [log_half]
    have q := secant (by norm_num) r lo h endpt (by linarith only [k])
    rw [show u = 1 - t by linarith only [e]]
    linarith only [q,cw]

theorem residual_secant {t : ℝ} (lo : 1/128 ≤ t) (hi : t ≤ 0.5) :
    0.499 * (t*log t) + 0.311*t ≤ -0.015 := by
  have q := secant (A:=-0.015/0.499) (B:=-0.311/0.499) (by norm_num) (by norm_num)
    lo hi (by linarith only [log_cut]) (by linarith only [log_half])
  linarith only [q]

#print axioms middle_secant
#print axioms residual_secant
end Witness

end Response.Zigzag.Replica.FibreRepair
