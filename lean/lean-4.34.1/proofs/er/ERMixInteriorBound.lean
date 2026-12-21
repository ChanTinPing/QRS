module

public import ERMixCap
@[expose] public section

/-! Split each interior price into four terms with controlled means. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)

def surcharge (d : ℝ) (a : Fin k) (s : Sample G) :=
  L G a s * cap G d a s + (k:ℝ)*A G a s + L G a s * others G a s / k +
    (k:ℝ)*(A G a s * marks G (bareLoss G) s)

theorem ok_others (a : Fin k) : OK G (others G a) :=
  OK.sum (univ.erase a) (u := L G) fun i _ => ok_L G i

theorem ok_cap (d : ℝ) (a : Fin k) : OK G (cap G d a) :=
  (OK.const G _).add (((ok_marks G _).sub (OK.const G _)).sq.div _)

theorem ok_extra (d : ℝ) (a : Fin k) : OK G (surcharge G d a) :=
  ((((ok_L G a).mul (ok_cap G d a)).add ((ok_A G a).scale k)).add
    (((ok_L G a).mul (ok_others G a)).div k)).add (((ok_A G a).mul (ok_marks G _)).scale k)

theorem ok_charge (hk : 2 ≤ k) (a : Fin k) :
    OK G (fun s => Ta hk G a s * log (T hk G s)) := by
  refine ((ok_T hk G).entropy (T_nonneg hk G)).abs.mono fun s => ?_
  rw [entropyMass,abs_mul,abs_mul,abs_of_nonneg (Ta_nonneg hk G a s),
    abs_of_nonneg (T_nonneg hk G s)]
  exact mul_le_mul_of_nonneg_right (Ta_le_T hk G a s) (abs_nonneg _)

include w
theorem interior_point (a : Fin k) (s : Sample G) :
    (k:ℝ)*(Ta w.hk G a s * log (T w.hk G s)) ≤ surcharge G d a s := by
  have kp := w.kp
  have h := lik_nn G w a s
  have ha := (A_unit G a s).1
  have b : 0 ≤ marks G (bareLoss G) s := sum_nonneg fun i _ => (bareLoss_bounds G w _).1
  rcases le_total (log (T w.hk G s)) 0 with e|e
  · apply le_trans (mul_nonpos_of_nonneg_of_nonpos kp.le
      (mul_nonpos_of_nonneg_of_nonpos (Ta_nonneg w.hk G a s) e))
    have c := cap_nn G w a s
    have t := others_nn G w a s
    unfold surcharge
    positivity
  have t := mul_le_mul_of_nonneg_right (Ta_le w.hk G a s) e
  rw [add_mul] at t
  have m := t.trans (add_le_add (mul_le_mul_of_nonneg_left (log_cap G w a s)
    (div_nonneg h kp.le)) (mul_le_mul_of_nonneg_left (log_global G w s) ha))
  apply (mul_le_mul_of_nonneg_left m kp.le).trans_eq
  have aa : L G a s * A₀ G s = A G a s := div_mul_cancel₀ _ (A₀_pos w.hk G s).ne'
  unfold surcharge
  conv_rhs => lhs; lhs; rhs; rw [←aa]
  field_simp

#print axioms interior_point
end Response.ERLower.Mixed
