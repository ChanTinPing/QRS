module

public import Response.Regular.TwinLimits
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular.Residual

def scale (k n : ℕ) (p : ℝ) :=
  (((n:ℝ)+1)/(k:ℝ)^2) * q p k *
    (((k:ℝ)^4 * (1-2*p)^n) / (k*Z p k (n+1)))^2 * (2*exp 3)

theorem scales (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) → scale k n p ≤ 0.001 := by
  refine window_transfer C (fun k _ p =>
    p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5))) (fun k n p => scale k n p ≤ 0.001) ?_
  intro α f r j p hr hj g
  have h := band_of_interval hr g
  have y := plus_one_window hr hj
  have t : Tendsto (fun i => ((j i:ℝ)+1)/(r i:ℝ)^2) f (𝓝 0) := by
    have e := (y.mul (inverse_size hr)).add ((log_ratio hr).const_mul 2)
    norm_num at e
    refine e.congr' (Eventually.of_forall fun i => ?_)
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  have b := (band_decay hr hj h 2).div (scaled_Z hr y h) (by norm_num)
  have z := ((t.mul (q_limit hr h)).mul (b.pow 2)).mul_const (2*exp 3)
  norm_num at z
  exact (z.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<0.001))).mono fun _ s => s.le

end Response.Regular.Residual
