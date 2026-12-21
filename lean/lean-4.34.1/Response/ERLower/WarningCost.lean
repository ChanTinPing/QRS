module

public import Response.ERLower.RateBridge
@[expose] public section

open Real Response.ER Response.Overlap
noncomputable section
namespace Response.ERLower

/-- Exact base change for the finite warning fibre bound. The two occurring
powers of 2 describe different costs: isolated soft vertices versus the
closure/reverse-multiplicity budget. -/
theorem warning_fibre_exponent {W E rate : ℝ} {b r n bad : ℕ} {t : ℝ}
    (ht : 0 < t)
    (h : W * ((2:ℝ)^b * t^r)^2 ≤ E * (2 * ((t+1)^n * 2^bad))^2)
    (hE : E ≤ exp (n * rate)) :
    W ≤ exp (n * rate - 2 * (b * log 2 + r * log t) +
                        2 * (log 2 + n * log (t+1) + bad * log 2)) := by
  have exp_pow {x : ℝ} (hx : 0 < x) (j : ℕ) : x^j = exp (j * log x) := by
    rw [exp_nat_mul,exp_log hx]
  have hF : ((2:ℝ)^b * t^r)^2 = exp (2 * (b * log 2 + r * log t)) := by
    rw [exp_pow (by norm_num : (0:ℝ) < 2) b,exp_pow ht r,← exp_add,← exp_nat_mul]
    norm_num
  have hJ : (2 * ((t+1)^n * (2:ℝ)^bad))^2 = exp (2 * (log 2 + n * log (t+1) + bad * log 2)) := by
    calc
      _ = (exp (log 2) * (exp (n*log (t+1)) * exp (bad*log 2)))^2 := by
        simp only [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),exp_log (by positivity : 0 < t+1)]
      _ = _ := by
        rw [← exp_add,← exp_add,← exp_nat_mul]
        congr 1
        push_cast
        ring
  rw [hF,hJ] at h
  apply le_of_mul_le_mul_right _ (exp_pos (2 * (b * log 2 + r * log t)))
  refine h.trans ((mul_le_mul_of_nonneg_right hE (exp_pos _).le).trans_eq ?_)
  rw [← exp_add,← exp_add]
  congr 1
  ring

/-- Constant slack in the finite-fibre losses closes the mixed warning estimate.
This theorem is conditional on the graph-independent extension estimate and
the actual finite fibre inequality, not on a hypothetical matrix law. -/
theorem mixed_warning_exponential {W E d : ℝ} {k b r n bad : ℕ} {t : ℝ}
    (hk : 100000000 ≤ k) (hw : d ∈ Set.Icc (left k) (right k))
    (hn : 0 < n) (ht : 0 < t)
    (h : W * ((2:ℝ)^b * t^r)^2 ≤ E * (2 * ((t+1)^n * 2^bad))^2)
    (hs : (0.49 : ℝ)/k ≤ (b : ℝ)/n)
    (hE : E ≤ exp (n * (2 * ordinary k d - 0.39 / (k : ℝ))))
    (hcost : ((2 * (log 2 + n * log (t+1) + bad * log 2)) - 2 * r * log t) / n
        ≤ 0.02 / (k : ℝ)) :
    W ≤ exp (n * (2 * score k d - 0.02 / (k : ℝ))) := by
  let loss : ℝ := 2 * (log 2 + n * log (t+1) + bad * log 2) - 2 * r * log t
  have hcost' : loss / n ≤ 0.02 / (k : ℝ) := hcost
  have hh := mixed_warning_margin hk hw (rate := 2*ordinary k d - 0.39/(k:ℝ))
    (fibre := (b:ℝ)/n) (error := loss/n) le_rfl hs hcost'
  apply (warning_fibre_exponent ht h hE).trans
  apply exp_le_exp.mpr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq := mul_le_mul_of_nonneg_left hh hn'.le
  convert hq using 1 <;> (unfold loss; field_simp; ring)

end Response.ERLower

#print axioms Response.ERLower.warning_fibre_exponent
#print axioms Response.ERLower.mixed_warning_exponential
