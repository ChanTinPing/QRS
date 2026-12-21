module

public import ERMixTotals
public import ERMixLow
@[expose] public section

/-! The mixed-grid obstruction. The complementary edge is used
when the low group is small, including the empty group. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)
open Low (frac frac_nn)

namespace Groups
variable {G} (R : Groups G)
  (huge : (10:ℝ)^80 ≤ log k)
  (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) (hs : 0 < phi k d (Chart.priorLaw G.law))
include w huge hw hs

theorem small (hb : frac R.B < 1/2) :
    E G d (fun s => entropyMass (T w.hk G s)) ≤ d/2 * edgeCost G := by
  have bp : frac R.B = 0 ∨ 1/(k:ℝ) ≤ frac R.B := by
    rcases R.B.eq_empty_or_nonempty with e|e
    · left; simp [e,frac]
    · right; exact div_le_div_of_nonneg_right (by exact_mod_cast card_pos.mpr e) w.kp.le
  have a := absorb_small w huge _ _ _ (frac_nn R.B) (frac_nn R.H) (frac_nn R.I)
    (R.full w) hb (R.nonhi w) bp
  have b := low_small G w R.B hw R.low hb
  have h := part_le R.H (fun x _ => (high_prices G w hw hs x).1)
  have i := part_le R.I (f := innerCost G w.hk d) (g := fee G d)
    (e := -(0.000000000000001*log k)) fun x hx => by
      linarith only [(inner_prices G w hw huge x (R.mid x hx).1 (R.mid x hx).2).1]
  have l := div_le_div_of_nonneg_right
    (sum_le_sum (s:=R.B) fun x _ => fee_floor G w x) w.kp.le
  rw [sum_const,nsmul_eq_mul] at l
  apply (R.star_le w hw).trans
  apply le_trans _ (R.fee_edge w)
  unfold frac at a h i ⊢
  unfold part at h i ⊢
  simp only [div_eq_mul_inv] at a b h i l ⊢
  linarith only [a,b,h,i,l]

theorem large (hb : 1/2 ≤ frac R.B) :
    E G d (fun s => entropyMass (T w.hk G s)) ≤ d/2 * edgeCost G := by
  have a := absorb_large w huge _ _ _ (frac_nn R.B) (frac_nn R.H) (frac_nn R.I)
    (R.full w) hb (R.nonlo w)
  have b := low_large G w R.B hw R.low hb
  have h := part_le R.H (fun x _ => (high_prices G w hw hs x).2)
  have i : part R.I (innerCost G w.hk d) ≤ part R.I (direct G d) :=
    div_le_div_of_nonneg_right (sum_le_sum fun x hx =>
      (inner_prices G w hw huge x (R.mid x hx).1 (R.mid x hx).2).2) w.kp.le
  have extra : 0 ≤ frac R.I + 1/k := add_nonneg (frac_nn _) (by positivity)
  have cost := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (rate_window w).2 w.kp.le)
    (show 0 ≤ frac R.H + frac R.I + 1/k by linarith [frac_nn R.H])
  have over := mul_nonneg (div_nonneg w.Lpos.le w.kp.le) extra
  have keep := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (rate_min w) w.kp.le) (Low.Q_nn G R.B)
  have nn := mul_nonneg (div_nonneg w.Lpos.le w.kp.le) (Low.Q_nn G R.B)
  have hn := mul_nonneg (div_nonneg w.Lpos.le w.kp.le) (frac_nn R.H)
  apply (R.star_le w hw).trans
  apply le_trans _ (R.direct_edge w)
  unfold Low.Q at keep nn
  unfold frac at a cost over h hn ⊢
  simp only [div_eq_mul_inv] at a b cost over h hn keep nn ⊢
  linarith only [a,b,h,i,over,cost,hn,keep,nn]

end Groups

include w in
theorem grid_sign (huge : (10:ℝ)^80 ≤ log k) : Chart.MixedGridSign w.hk d := by
  intro G hw hs lo hi
  obtain ⟨R⟩ := groups_exist G lo hi
  rw [value_eq,sub_nonpos]
  rcases lt_or_ge (frac R.B) (1/2) with e|e
  · exact R.small w huge hw hs e
  · exact R.large w huge hw hs e

#print axioms grid_sign
end Response.ERLower.Mixed
