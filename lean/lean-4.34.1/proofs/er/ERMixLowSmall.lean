module

public import ERMixLowMiss
public import ERMixLowMoment
public import ERMixLowEntropy
@[expose] public section

/-! The uncentred bound retains the fraction of the low group
as a factor even for blocks with only one colour. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Low
variable (h : Scale k d) (B : Finset (Fin k))

include h

theorem numeric_small {b : ℝ} (bn : 0 ≤ b) (bu : b ≤ 1) :
    (1+1/(k:ℝ)) * (b^2+b*(8*log k*W k/k)) +
      (1+(k:ℝ)) * (b^2*W k/(k:ℝ)^2) ≤ b*(b + exp (-0.9*log k)) := by
  have kp := h.kp
  have kl : 1 ≤ (k:ℝ) := by linarith [h.huge]
  have hl : 1 ≤ log k := by linarith [h.hL]
  have w : 1 ≤ W k := Real.one_le_exp_iff.mpr (by linarith)
  have wp := W_pos (k:=k)
  have lp := h.Lpos
  have hk : 1 + 1/(k:ℝ) ≤ 2 := by
    have q := (div_le_one kp).mpr kl
    linarith
  have bq : b^2 ≤ b := by nlinarith
  have t : (1/(k:ℝ)) * b^2 ≤ b * (W k / k) := by
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) kp.le
  have q : (1+(k:ℝ)) * (b^2*W k/(k:ℝ)^2) ≤ 2*b*(W k/k) := by
    refine (mul_le_mul (by linarith : 1+(k:ℝ) ≤ 2*k)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bq wp.le) (sq_nonneg _))
      (by positivity) (by positivity)).trans_eq ?_
    field_simp
  have cost : 3 * W k/k + 16 * log k*W k/k ≤ exp (-0.9*log k) := by
    refine le_trans ?_ (under h)
    rw [← add_div,← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) wp.le) kp.le
  have c := mul_le_mul_of_nonneg_left cost bn
  have cn := mul_le_mul_of_nonneg_right hk (show 0 ≤ b*(8*log k*W k/k) by positivity)
  simp only [div_eq_mul_inv] at t q c cn ⊢
  linarith only [t,q,c,cn]

theorem second_small (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1))
    (hB : ∀ a ∈ B, t G a a ≤ 0.000001) :
    E G d (fun s => TG h.hk G B s ^ 2) ≤
      frac B * (frac B + exp (-0.9*log k)) := by
  have kp := h.kp
  let x := 1+1/(k:ℝ)
  let y := 1+(k:ℝ)
  have bound (s) : TG h.hk G B s ^ 2 ≤ x * R G B s ^ 2 + y * miss G B s ^ 2 := by
    refine (pow_le_pow_left₀ (TG_nonneg h.hk G B s) (TG_le G h B s) 2).trans ?_
    unfold x y
    field_simp
    nlinarith only [sq_nonneg (R G B s - k*miss G B s)]
  have a := (ok_R G B).sq.scale x
  have b := (ok_miss G B).sq.scale y
  have e := E_mono h.pos.le (ok_TG h.hk G B).sq (a.add b) bound
  rw [E_add h.pos.le a b,E_scale,E_scale] at e
  exact e.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (R_second G h B hB) (show 0 ≤ x by unfold x; positivity))
    (mul_le_mul_of_nonneg_left (miss_low G h B hw hB) (show 0 ≤ y by unfold y; positivity))).trans
      (numeric_small h (frac_nn B) (frac_le h B)))

#print axioms second_small

end Low
end Response.ERLower.Mixed
