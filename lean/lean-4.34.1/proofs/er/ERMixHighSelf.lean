module

public import ERMixTie
public import ERMixStarCal
@[expose] public section

/-! Uniform self bound with no fixed charge for an almost
revealed colour. The small error remains proportional to its deficit. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)

include w
theorem tie_sum (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) (a : Fin k) :
    E G d (fun s => (∑ b ∈ univ.erase a, product G (jointRel G a b) s) *
        marks G (loss G a) s) ≤ d / k * deficit G a * (4/k) := by
  simp only [sum_mul]
  rw [E_sum w.pos.le _ (u := fun b s => product G (jointRel G a b) s * marks G (loss G a) s)
    (fun _ _ => (OK.prod G _).mul (ok_marks G _))]
  refine (sum_le_sum fun b _ => tie_mark G w hw a b).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have h : (((univ.erase a).card):ℝ) ≤ k := by
    exact_mod_cast (show (univ.erase a).card ≤ k by simp)
  have kp := w.kp
  have dp := w.pos
  have nn := deficit_nn G a
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp
  ring

theorem self_loss (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) (a : Fin k) :
    d / k * deficit G a * (1-4/k) ≤
    (k:ℝ) * E G d (fun s => Ta w.hk G a s * marks G (loss G a) s) := by
  have m := ok_marks G (loss G a)
  have t := OK.sum (univ.erase a) (u := fun b => product G (jointRel G a b))
    fun _ _ => OK.prod G _
  have h := E_mono w.pos.le (((ok_L G a).mul m).sub (t.mul m))
    (((ok_Ta w.hk G a).mul m).scale k) fun s => by
      rw [←sub_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (ta_floor G w a s) (mark_nn G a s)
  rw [E_sub w.pos.le ((ok_L G a).mul m) (t.mul m),E_scale] at h
  refine le_trans ?_ h
  rw [mul_sub,mul_one]
  exact sub_le_sub (by rw [div_mul_eq_mul_div]; exact main_mark G w a) (tie_sum G w hw a)

theorem high_self (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) (a : Fin k) :
    (k:ℝ) * E G d (fun s => entropyMass (Ta w.hk G a s)) ≤
    C w.hk G d - d / k * deficit G a * (1-4/k) := by
  have m := ok_Ta w.hk G a
  have x := m.mul (ok_log_Z₀ w.hk G).neg
  have y := m.mul (ok_marks G (loss G a))
  have e := E_mono w.pos.le (m.entropy (Ta_nonneg w.hk G a)) (x.sub y) (ta_entropy G w a)
  rw [E_sub w.pos.le x y,E_Ta_log] at e
  refine (mul_le_mul_of_nonneg_left e w.kp.le).trans ?_
  rw [mul_sub,mul_div_cancel₀ _ w.kp.ne']
  exact sub_le_sub le_rfl (self_loss G w hw a)

#print axioms high_self
end Response.ERLower.Mixed
