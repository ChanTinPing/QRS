module

public import Response.Regular.SwitchCoefficients
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

theorem derivative_sum_bound {k A V X Y W E : ℝ} (hk : 1 ≤ k) (hl : 1 ≤ log k)
    (ha : 20000000 ≤ A) (hv : 0 ≤ V) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hw : 0 ≤ W) (he : 0 ≤ E) :
    let z := reciprocalRoot k
    let a := k*(1056*z*V + 32*lineEps k*E)
    2048*log k/k*(2240*X+a) + 2048*log k/k*(2240*Y+a) +
      8192*log k/k^3*(448*k^2*z*W + 448*k^3*z*V) ≤
    derivativeBase A k*z*V + derivativeBase A k*z^2*(V+X+Y+z*W) + derivativeCap A k*E := by
  intro z a
  have n : 0 < k := by linarith
  have p : 0 < log k := by linarith
  have r : 0 < z := (root_scale hk).1
  have u : 20000000*log k ≤ derivativeBase A k := mul_le_mul ha
    (le_self_pow₀ hl (by norm_num : (6:ℕ) ≠ 0)) p.le (by linarith)
  have c : 20000000/log k^4 ≤ derivativeCap A k := div_le_div_of_nonneg_right ha (by positivity)
  have q : z^2 = 1/k := (eq_div_iff n.ne').mpr (root_scale hk).2.2
  refine le_trans ?_ (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u r.le) hv)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u (sq_nonneg z))
        (show 0 ≤ V+X+Y+z*W by positivity))) (mul_le_mul_of_nonneg_right c he))
  rw [q]
  unfold a lineEps
  field_simp
  ring_nf
  linarith only [show 0 ≤ log k^5*k*z*V by positivity,
    show 0 ≤ log k^5*V by positivity,show 0 ≤ log k^5*X by positivity,
    show 0 ≤ log k^5*Y by positivity,show 0 ≤ log k^5*z*W by positivity,
    show 0 ≤ k*E by positivity]

end Response.Regular
