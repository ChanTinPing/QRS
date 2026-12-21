module

public import Response.Overlap.CostPrice
public import Response.Overlap.Band
@[expose] public section
open Real
noncomputable section
namespace Response.Overlap
variable {k d δ : ℝ}
theorem Window.band (h : Window k d) (hδ : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) (hb : 512 ≤ δ^2*log k) :
    Band k d δ ((1+δ/2)*log k) (1-δ/4) (δ/8) := by
  have hp : 0 < k := by linarith [h.size]
  have hl : 0 < log k := log_pos (by linarith [h.size])
  have he : 512 ≤ δ*log k :=
    hb.trans (mul_le_mul_of_nonneg_right (by nlinarith) hl.le)
  have hg : 4*((1+δ/2)*log k) ≤ exp (δ*log k/4) := by
    apply le_trans _ (quadratic_le_exp_of_nonneg (by positivity))
    linarith [mul_le_mul_of_nonneg_right hb hl.le,mul_le_mul_of_nonneg_right hu hl.le]
  have hi := hg.trans (show exp (δ*log k/4) ≤ k from
    (exp_le_exp.mpr (show δ*log k/4 ≤ log k by
      linarith [mul_le_mul_of_nonneg_right hu hl.le])).trans_eq (exp_log hp))
  refine ⟨hδ,hu,ht,by positivity,by linarith,?_,by linarith,h.price_small hδ hu hb,
    by linarith,by linarith,by positivity,by linarith⟩
  rw [Real.le_log_iff_exp_le (by positivity),le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left hg (exp_pos _).le)
  rw [← exp_add]
  apply (exp_le_exp.mpr ?_).trans_eq (exp_log hp)
  linarith
end Response.Overlap
