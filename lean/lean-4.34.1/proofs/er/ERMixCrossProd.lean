module

public import ERMixRate
@[expose] public section

/-! A useful product inequality with the true prior denominator.
The correction for the random priors costs at most a factor 3k. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Cross
variable (h : Scale k d)

include h

theorem weighted_prod (f : G.D × G.X → ℝ)
    (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1) :
    E G d (fun s => product G f s / Z₀ h.hk G s) ≤
      3*(k:ℝ)*exp (d*(avg G.joint f - 1)) := by
  let g z := f z/(1-p G z)
  have gain : avg G.joint g ≤ avg G.joint f + 1/(k:ℝ)*(1+2/(k:ℝ)) := by
    rw [← avg_const G.joint ((1/(k:ℝ))*(1+2/(k:ℝ))),← Probe.add]
    refine Probe.mono _ fun z => ?_
    have q := mul_le_mul (p_unit G z).2 (p_ratio G h z)
      (div_nonneg zero_le_one (p_survive G h z).le) (by positivity)
    have q' := mul_le_of_le_one_left
      (mul_nonneg (p_unit G z).1 (div_nonneg zero_le_one (p_survive G h z).le)) (hf z).2
    refine le_trans ?_ (add_le_add le_rfl (q'.trans q))
    unfold g
    exact le_of_eq (by have := p_survive G h z; field_simp; ring)
  have hx : d * (avg G.joint g - 1) ≤
      d * (avg G.joint f - 1) + (2*log k + 4*(log k/k)) := by
    have hd := mul_le_mul_of_nonneg_left gain h.pos.le
    have hy := mul_le_mul_of_nonneg_right (Low.rate h) (show 0 ≤ 1+2/(k:ℝ) by positivity)
    simp only [div_eq_mul_inv] at hd hy ⊢
    linarith only [hd,hy]
  have hp := h.kp
  have he : exp (d*(avg G.joint g-1)) ≤ exp (d*(avg G.joint f-1)) * ((k:ℝ)^2 * 2) := by
    refine (exp_le_exp.mpr hx).trans ?_
    rw [Real.exp_add,Real.exp_add,two_mul,Real.exp_add,h.exp_log,←sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_small h (by linarith [div_nonneg h.Lpos.le hp.le])) (sq_nonneg _)) (exp_pos _).le
  have eq (s) : product G f s / A₀ G s = product G g s := by
    unfold A₀ product g
    rw [prod_div_distrib]
  have bd : E G d (fun s => product G f s / Z₀ h.hk G s) ≤
      E G d (fun s => product G f s + product G g s / k) := by
    simp only [div_eq_mul_inv]
    apply E_mono h.pos.le ((OK.prod G f).mul (ok_Z₀_inv h.hk G))
      ((OK.prod G f).add ((OK.prod G g).mul (OK.const G _)))
    intro s
    have n : 0 ≤ product G f s := prod_nonneg fun i _ => (hf _).1
    refine (mul_le_mul_of_nonneg_left (Z₀_inv h.hk G s) n).trans_eq ?_
    rw [← eq]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [E_add h.pos.le (OK.prod G _) ((OK.prod G _).div _),E_div,E_prod,E_prod] at bd
  refine bd.trans ((add_le_add le_rfl (div_le_div_of_nonneg_right he hp.le)).trans ?_)
  have f0 := exp_pos (d*(avg G.joint f-1))
  field_simp
  nlinarith [h.huge]

#print axioms weighted_prod

end Cross
end Response.ERLower.Mixed
