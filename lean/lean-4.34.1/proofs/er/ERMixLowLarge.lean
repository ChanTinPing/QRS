module

public import ERMixLowMiss
public import ERMixLowMoment
public import ERMixLowEntropy
@[expose] public section

/-! Combine centred and allocation errors when the low group
occupies at least half of the alphabet. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Low
variable (h : Scale k d) (B : Finset (Fin k))

include h

theorem numeric_large {v q : ℝ} (hv : 1/(k:ℝ) ≤ v) (hq : 0 ≤ q) :
    2*(2*(32 * log k / k * v + 4*(log k)^2 * W k / (k:ℝ)^2 * (2*q+512)) +
      2*(4*v*W k/k)) ≤ 0.01*v + 0.1*(log k/k)*q := by
  have kp := h.kp
  have hl : 1 ≤ log k := by linarith [h.hL]
  have small := (div_le_iff₀ kp).mp (tiny h)
  have k1 : 10^8 * log k ≤ (k:ℝ) := by nlinarith [h.strong]
  have k2 : 10^8 * W k ≤ (k:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (log k)^2 by nlinarith) (W_pos (k:=k)).le]
  have hk1 : 10^8 * log k / k ≤ 1 := (div_le_iff₀ kp).mpr (by linarith)
  have hk2 : 10^8 * W k / k ≤ 1 := (div_le_iff₀ kp).mpr (by linarith)
  have v0 : 0 ≤ v := (div_nonneg zero_le_one kp.le).trans hv
  have b1 := mul_le_mul_of_nonneg_right hk1 v0
  have b2 := mul_le_mul_of_nonneg_right hk2 v0
  have p0 := div_nonneg zero_le_one kp.le
  have b3 := mul_le_mul_of_nonneg_right (tiny h) p0
  have b4 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (tiny h) p0).trans
    (show 1*(1/(k:ℝ)) ≤ log k/k by rw [one_mul]; exact div_le_div_of_nonneg_right hl kp.le)) hq
  have b5 := mul_nonneg (div_nonneg h.Lpos.le kp.le) hq
  simp only [div_eq_mul_inv,← inv_pow] at b1 b2 b3 b4 b5 hv ⊢
  linarith only [b1,b2,b3,b4,b5,hv,v0]

theorem variance_large (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1))
    (hB : ∀ a ∈ B, t G a a ≤ 0.000001) :
    2*V G B d (TG h.hk G B) ≤
      0.01*(1-frac B+1/k) + 0.1*(log k/k)*Q G B := by
  have ok := ((ok_R G B).sub (OK.const G (frac B))).sq
  have ok' := (ok_miss G univ).sq
  have bd := E_mono h.pos.le (((ok_TG h.hk G B).sub (OK.const G (frac B))).sq)
    ((ok.scale 2).add (ok'.scale 2)) (TG_dist G h B)
  rw [E_add h.pos.le (ok.scale _) (ok'.scale _),E_scale,E_scale] at bd
  have a := R_variance G h B hB hw
  have b := miss_all G h B hw hB
  have two : (0:ℝ) ≤ 2 := by norm_num
  exact (mul_le_mul_of_nonneg_left (bd.trans (add_le_add (mul_le_mul_of_nonneg_left a two)
    (mul_le_mul_of_nonneg_left b two))) two).trans
    (numeric_large h (le_add_of_nonneg_left (sub_nonneg.mpr (frac_le h B))) (Q_nn G B))

#print axioms variance_large

end Low
end Response.ERLower.Mixed
