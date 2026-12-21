module

public import Response.Regular.Coupling
public import Response.Regular.Moving
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem first_scale {k n : ℕ} {p : ℝ} (hk : 0 < (k:ℝ)) (hn : 1 ≤ n)
    (small : 3*p < 1) (hz : 0 < Z p k n) :
    (k:ℝ)^2*firstBound k n p/n = (k:ℝ)^4*(1-2*p)^n*((1-p)/(1-2*p))/(k*Z p k n) := by
  have a : 0 < 1-p := by linarith
  have b : 0 < 1-2*p := by linarith
  have c : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have u : (1-2*p)^(n-1) = (1-2*p)^n/(1-2*p) := by
    rw [eq_div_iff b.ne',← pow_succ,Nat.sub_add_cancel hn]
  have v : (1-p)^(n-1) = (1-p)^n/(1-p) := by
    rw [eq_div_iff a.ne',← pow_succ,Nat.sub_add_cancel hn]
  unfold firstBound
  rw [show 1-p/(1-p) = (1-2*p)/(1-p) by field_simp; ring,div_pow,u,v]
  field_simp

theorem second_scale {k n : ℕ} {p : ℝ} (hk : 0 < (k:ℝ)) (hn : 2 ≤ n)
    (small : 3*p < 1) (hz : 0 < Z p k n) :
    (k:ℝ)^4*secondBound k n p/(n:ℝ)^2 =
      (k:ℝ)^6*(1-3*p)^n*((1-p)/(1-3*p))^2/(k*Z p k n) := by
  have a : 0 < 1-p := by linarith
  have b : 0 < 1-3*p := by linarith
  have c : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have u : (1-3*p)^(n-2) = (1-3*p)^n/(1-3*p)^2 := by
    rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel hn]
  have v : (1-p)^(n-2) = (1-p)^n/(1-p)^2 := by
    rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel hn]
  unfold secondBound
  rw [show 1-2*(p/(1-p)) = (1-3*p)/(1-p) by field_simp; ring,div_pow,u,v,div_pow]
  field_simp

variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ} {p : ι → ℝ}

theorem band_zero (hr : Tendsto r f atTop) (h : InBand r p f) :
    Tendsto p f (𝓝 0) := by
  have t := (band_scaled hr h).mul (inverse_size hr)
  rw [mul_zero] at t
  refine t.congr' ?_
  filter_upwards [large_size hr] with i a
  have g : 0 < (r i:ℝ) := by linarith
  field_simp

theorem moment_limits (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f)
    (n : ∀ᶠ i in f, 2 ≤ j i) :
    Tendsto (fun i => (r i:ℝ)^2*firstBound (r i) (j i) (p i)/j i) f (𝓝 1) ∧
    Tendsto (fun i => (r i:ℝ)^4*secondBound (r i) (j i) (p i)/(j i:ℝ)^2) f (𝓝 1) := by
  have a := band_zero hr h
  have b := scaled_Z hr hj h
  have e := (a.const_mul 3).eventually (gt_mem_nhds (by norm_num : 3*(0:ℝ)<1))
  have z := b.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  have u (c : ℝ) : Tendsto (fun i => (1-p i)/(1-c*p i)) f (𝓝 1) := by
    simpa [Pi.div_def] using (a.const_sub 1).div ((a.const_mul c).const_sub 1) (by norm_num)
  constructor
  · have l := ((band_decay hr hj h 2).mul (u 2)).div b (by norm_num)
    norm_num at l
    refine l.congr' ?_
    filter_upwards [large_size hr,n,e,z] with i k m y o
    exact (first_scale (by linarith : 0 < (r i:ℝ)) (show 1 ≤ j i by omega)
      y (pos_of_mul_pos_right o (Nat.cast_nonneg _))).symm
  · have l := ((band_decay hr hj h 3).mul ((u 3).pow 2)).div b (by norm_num)
    norm_num at l
    refine l.congr' ?_
    filter_upwards [large_size hr,n,e,z] with i k m y o
    exact (second_scale (by linarith : 0 < (r i:ℝ)) m y
      (pos_of_mul_pos_right o (Nat.cast_nonneg _))).symm

end Response.Regular
