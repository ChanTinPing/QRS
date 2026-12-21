module

public import Response.Regular.ResidualWeightScale
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular.Residual

def listScale (k n : ℕ) (p : ℝ) :=
  (((k:ℝ)^4 * (1-2*p)^n) / (k*Z p k (n+1))) * q p k /
    (k*(1-k*p)) * exp 2

theorem repair_scales (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧ (1-k*p)*Z p k n = Y p k n →
      0 < 1-2*p ∧ listScale k n p * weightScale k n p ≤ 1/100 := by
  refine window_transfer C (fun k n p =>
    p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧ (1-k*p)*Z p k n = Y p k n)
    (fun k n p => 0 < 1-2*p ∧ listScale k n p * weightScale k n p ≤ 1/100) ?_
  intro α f r j p hr hj g
  have h := band_of_interval hr (g.mono fun _ u => u.1)
  have w := wildcard_limit hr hj h (g.mono fun _ u => u.2)
  have t : Tendsto (fun i => (j i:ℝ)/(r i:ℝ)^2) f (𝓝 0) := by
    have e := (hj.mul (inverse_size hr)).add ((log_ratio hr).const_mul 2)
    norm_num at e
    refine e.congr' (Eventually.of_forall fun i => ?_)
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  have v := ((band_zero hr h).const_mul 2).const_sub 1
  norm_num at v
  have y := ((inverse_size hr).div w (by norm_num)).add (t.div v (by norm_num))
  have b := (band_decay hr hj h 2).div (scaled_Z hr (plus_one_window hr hj) h) (by norm_num)
  have a := (((b.mul (q_limit hr h)).div w (by norm_num)).mul_const (exp 2))
  have z := a.mul (((y.mul (q_limit hr h)).mul b).mul_const (8*exp 2))
  norm_num at z
  filter_upwards [v.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
    z.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100))] with i a b
  exact ⟨a,b.le⟩

end Response.Regular.Residual
