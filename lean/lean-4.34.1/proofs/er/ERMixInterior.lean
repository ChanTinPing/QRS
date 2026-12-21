module

public import ERMixInteriorBound
@[expose] public section

/-! A uniform interior estimate with an explicit square-root error.
An interior second moment is used only when extracting the margin. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)

include w
theorem cap_price (a : Fin k) :
    E G d (fun s => L G a s * cap G d a s) ≤ baseCap G a + 128*√(log k) := by
  have m := ((ok_marks G (logRel G a)).sub (OK.const G (center G d a))).sq
  unfold cap
  simp only [mul_add,←mul_div_assoc]
  rw [E_add w.pos.le ((ok_L G a).mul (OK.const G _)) (((ok_L G a).mul m).div _),
    E_mul_const,E_div,Low.E_L G w,one_mul]
  apply add_le_add le_rfl
  rw [div_le_iff₀ (sqrt_pos.mpr w.Lpos),mul_assoc,Real.mul_self_sqrt w.Lpos.le]
  exact tilt_square G w a

theorem interior (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) (a : Fin k) :
    (k:ℝ) * E G d (fun s => Ta w.hk G a s * log (T w.hk G s)) ≤
      max (2*g G a - 1) 0 * log k + 140*√(log k) := by
  have h := E_mono w.pos.le ((ok_charge G w.hk a).scale k) (ok_extra G d a)
    (interior_point G w a)
  have l := (ok_L G a).mul (ok_cap G d a)
  have m := (ok_A G a).scale k
  have n := ((ok_L G a).mul (ok_others G a)).div k
  have p := ((ok_A G a).mul (ok_marks G (bareLoss G))).scale k
  unfold surcharge at h
  rw [E_scale,E_add w.pos.le ((l.add m).add n) p,E_add w.pos.le (l.add m) n,
    E_add w.pos.le l m,E_scale,E_scale,E_div] at h
  have b : (k:ℝ) * E G d (A G a) ≤ 1 := by
    have kp := w.kp
    apply (mul_le_mul_of_nonneg_left (A_decay G w hw a) kp.le).trans
    field_simp
    linarith [w.huge]
  have c : E G d (fun s => L G a s * others G a s) / k ≤ 6 :=
    (div_le_iff₀ w.kp).mpr (tilt_row G w a)
  have u := cap_price G w a
  unfold baseCap at u
  have v : 1 ≤ √(log k) := Real.one_le_sqrt.mpr (by linarith [w.hL])
  linarith only [h,u,v,b,c,A_charge G w hw a]

#print axioms interior
end Response.ERLower.Mixed
