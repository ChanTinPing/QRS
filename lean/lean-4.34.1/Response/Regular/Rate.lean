module

public import Response.Regular.Loss
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def annealed (k d : ℕ) := log k + (d:ℝ)/2*log ((k-1:ℝ)/k)
def warningRate (k d : ℕ) (p : ℝ) := log (Z p k d) - (d:ℝ)/2*log (q p k)

theorem rate_identity {k d : ℕ} {p : ℝ} (hk : 2 ≤ (k:ℝ))
    (hp : 0 ≤ p) (cap : k*p ≤ 1) (z : 0 < Z p k d) :
    warningRate k d p - annealed k d =
      (d:ℝ)/2*log ((1-p)^2 / (q p k*((k-1:ℝ)/k))) -
        log (term₁ p k d / Z p k d) := by
  have a : 0 < (k:ℝ) := by linarith
  have b : 0 < 1-p := by nlinarith
  have c : 0 < q p k := by unfold q; nlinarith
  have e : 0 < (k-1:ℝ)/k := div_pos (by linarith) a
  unfold warningRate annealed term₁
  rw [log_div (pow_pos b 2).ne' (mul_pos c e).ne', log_mul c.ne' e.ne', log_pow,
    log_div (by positivity) z.ne',log_mul a.ne' (by positivity),log_pow]
  push_cast
  ring

variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ} {p : ι → ℝ}

theorem degree_small (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) :
    Tendsto (fun i => (j i:ℝ)/(r i:ℝ)^2) f (𝓝 0) := by
  have g := (hj.mul (inverse_size hr)).add ((log_ratio hr).const_mul 2)
  norm_num at g
  refine g.congr' ?_
  filter_upwards [large_size hr] with i k
  have a : 0 < (r i:ℝ) := by linarith
  field_simp
  ring

theorem correction_limit (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f) :
    Tendsto (fun i => r i*((j i:ℝ)/2)*log ((1-p i)^2/(q (p i) (r i)*((r i-1:ℝ)/r i)))) f
      (𝓝 0) := by
  have g := (degree_small hr hj).const_mul 8
  rw [mul_zero] at g
  have e := hr.eventually (eventually_ge_atTop 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g ?_ ?_
  · filter_upwards [h,band_admissible hr h,e] with i u l k
    exact mul_nonneg (by positivity)
      (edge_correction (by exact_mod_cast k) l.1 l.2 u.2).1
  · filter_upwards [h,band_admissible hr h,e] with i u l k
    have a : 2 ≤ (r i:ℝ) := by exact_mod_cast k
    have b : 0 < (r i:ℝ) := by linarith
    refine (mul_le_mul_of_nonneg_left (edge_correction a l.1 l.2 u.2).2
      (by positivity : 0 ≤ r i*((j i:ℝ)/2))).trans_eq ?_
    field_simp; ring

/-- The two exponents differ by -1/(2k) + o(1/k), uniformly along
the full sublinear window and the whole bracket. -/
theorem rate_shift (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f) :
    Tendsto (fun i => r i*(warningRate (r i) (j i) (p i) - annealed (r i) (j i))) f
      (𝓝 (-(1/2))) := by
  have g := (correction_limit hr hj h).sub (logarithmic_loss hr hj h)
  rw [zero_sub] at g
  refine g.congr' ?_
  filter_upwards [band_admissible hr h,hr.eventually (eventually_ge_atTop 2),
    (scaled_Z hr hj h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with i l k z
  have a : 2 ≤ (r i:ℝ) := by exact_mod_cast k
  rw [rate_identity a l.1 l.2 (pos_of_mul_pos_right z (Nat.cast_nonneg _))]
  ring

end Response.Regular
