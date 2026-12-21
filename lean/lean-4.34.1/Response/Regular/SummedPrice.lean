module

public import Response.Regular.DerivativePrice
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] {k D z α β K : ℝ}
variable {r μ e V W : Labels C → ℝ}

def localPrice (z α β K : ℝ) := 8*slopeCost z α β + 4000000000000*K*z

theorem summed_price (c : RowCosts k D r μ e V W)
    (rn : ∀ a, 0 ≤ r a) (mn : ∀ a, 0 < μ a)
    (hk : 1 ≤ k) (hz : z = reciprocalRoot k) (d : 0 ≤ D) (hc : 0 ≤ K)
    (G F I : Labels C → ℝ)
    (center : ∑ a, μ a * F a = 0)
    (der : ∀ a, |F a| ≤ α*z*V a + α*z^2*W a + β*e a)
    (rem : ∀ a, log (G a) - F a ≤ I a +
      K*((softRow a+z^2)*(V a)^2 + z^2*V a*W a + z^4*(W a)^2)) :
    (∑ a, r a * log (G a)) ≤ (∑ a, cost (r a) (μ a))/16 +
      (∑ a, r a * I a) + localPrice z α β K * D := by
  subst z
  let z := reciprocalRoot k
  obtain ⟨p,u,q⟩ := root_scale hk
  have a := star_sum r μ G F W V softRow I (by norm_num : (0:ℝ) < 1/16)
    p.le u hc rn mn center rem
  have b := derivative_price c (fun i => add_nonneg (mn i).le (rn i)) q d F der
  simp_rw [add_comm (μ _) (r _)] at b
  have reduce (f : Labels C → ℝ) :
      (∑ i, r i * f i^2) ≤ ∑ i, (μ i+r i) * f i^2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mn i).le)
      (sq_nonneg _)
  have small : 1000000000*D/k ≤ 1000000000*z*D := by
    rw [div_le_iff₀ (by linarith : 0 < k)]
    have h : 1 ≤ z*k := by
      have r : z^2 ≤ z := by unfold z; nlinarith
      exact q.ge.trans (mul_le_mul_of_nonneg_right r (by linarith : 0 ≤ k))
    linarith only [mul_le_mul_of_nonneg_right h d]
  have q₁ := mul_le_mul_of_nonneg_left ((reduce V).trans c.base) p.le
  have q₂ := mul_le_mul_of_nonneg_left ((reduce W).trans c.masked)
    (show 0 ≤ z^3 by unfold z; positivity)
  have q₃ : z^3 * (2400000000000*k*D) = 2400000000000*z*D := by
    linarith only [congrArg (fun t => t*(2400000000000*z*D)) (show z^2*k = 1 from q)]
  rw [q₃] at q₂
  have g : (∑ i, r i*softRow i*V i^2) + 3/2*z*(∑ i, r i*V i^2) +
      3/2*z^3*(∑ i, r i*W i^2) ≤ 4000000000000*z*D := by
    unfold z at *
    linarith only [c.soft.trans small,q₁,q₂,mul_nonneg p.le d]
  unfold localPrice
  unfold z at g
  linarith only [a,b,mul_le_mul_of_nonneg_left g hc]

end Response.Regular
