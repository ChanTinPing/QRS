module

public import ERMixTilt
public import ERMixCompetitors
public import ERMixBareLoss
@[expose] public section

/-! A deterministic envelope for an interior colour. A quadratic
penalty around the tilted mean avoids any tail probabilities. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)

def baseCap (a : Fin k) := max (2*g G a - 1) 0 * log k + 1 + √(log k)
def cap (d : ℝ) (a : Fin k) (s : Sample G) := baseCap G a +
  (marks G (logRel G a) s - center G d a)^2 / √(log k)
def others (a : Fin k) (s : Sample G) := ∑ b ∈ univ.erase a, L G b s

include w
theorem lik_nn (a : Fin k) (s : Sample G) : 0 ≤ L G a s :=
  div_nonneg (A_unit G a s).1 (A₀_pos w.hk G s).le
theorem others_nn (a : Fin k) (s : Sample G) : 0 ≤ others G a s :=
  sum_nonneg fun _ _ => lik_nn G w _ _

theorem cap_nn (a : Fin k) (s : Sample G) : 0 ≤ cap G d a s := by
  have l := w.Lpos
  unfold cap baseCap
  positivity

theorem cap_exp (a : Fin k) (s : Sample G) : L G a s / k ≤ exp (cap G d a s) := by
  rcases (lik_nn G w a s).eq_or_lt with e|e
  · rw [←e,zero_div]; exact (exp_pos _).le
  rw [←log_le_iff_le_exp (div_pos e w.kp),log_div e.ne' w.kp.ne',L_mark G a s e.ne']
  let x := marks G (logRel G a) s - center G d a
  have m := mul_le_mul_of_nonneg_right (le_max_left (2*g G a-1) 0) w.Lpos.le
  have v : x - √(log k) ≤ x^2 / √(log k) := by
    rw [le_div_iff₀ (sqrt_pos.mpr w.Lpos)]
    nlinarith [sq_nonneg (x - √(log k))]
  unfold cap baseCap
  unfold x at v
  linarith only [center_le G w a,m,v]

theorem total_cap (a : Fin k) (s : Sample G) :
    T w.hk G s ≤ (1+(k:ℝ)*A₀ G s) * (L G a s / k + others G a s / k) := by
  have kp := w.kp
  have hp := A₀_pos w.hk G s
  have le (b : Fin k) : Ta w.hk G b s ≤ (1+(k:ℝ)*A₀ G s) * (L G b s / k) := by
    apply (Ta_le w.hk G b s).trans_eq
    unfold L
    field_simp
  rw [←Ta_sum]
  refine (sum_le_sum fun b _ => le b).trans_eq ?_
  rw [←mul_sum,←sum_div,←add_sum_erase _ _ (mem_univ a),add_div]
  rfl

theorem log_cap (a : Fin k) (s : Sample G) :
    log (T w.hk G s) ≤ cap G d a s + (k:ℝ)*A₀ G s + others G a s / k := by
  have n := cap_nn G w a s
  have b := mul_nonneg w.kp.le (A₀_pos w.hk G s).le
  have v := div_nonneg (others_nn G w a s) w.kp.le
  rcases (T_nonneg w.hk G s).eq_or_lt with e|e
  · rw [←e,log_zero]; positivity
  rw [log_le_iff_le_exp e,add_comm (cap G d a s),add_assoc,exp_add,exp_add]
  apply (total_cap G w a s).trans
  refine mul_le_mul (by linarith only [add_one_le_exp ((k:ℝ)*A₀ G s)])
    ?_ (add_nonneg (div_nonneg (lik_nn G w a s) w.kp.le) v) (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
  rw [mul_add,mul_one,add_comm (exp _ * _)]
  exact add_le_add (cap_exp G w a s) (le_mul_of_one_le_left v (one_le_exp_iff.mpr n))

#print axioms log_cap
end Response.ERLower.Mixed
