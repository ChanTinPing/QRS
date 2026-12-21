module

public import Response.Regular.Rate
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def deficit (k d : ℕ) := (2*k-1:ℝ)*log k-d

theorem annealed_error {k d : ℕ} (hk : 2 ≤ (k:ℝ)) :
    |k*annealed k d - deficit k d/2 + ((d:ℝ)/k-2*log k)/4| ≤ (d:ℝ)/(k:ℝ)^2 := by
  have a : 0 < (k:ℝ) := by linarith
  have b : (k:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div,div_le_div_iff₀ a (by norm_num)]; linarith
  have h := abs_log_sub_add_sum_range_le
    (show |(k:ℝ)⁻¹| < 1 by rw [abs_of_pos (by positivity)]; linarith) 2
  norm_num [Finset.sum_range_succ,abs_of_pos (show 0 < (k:ℝ)⁻¹ by positivity)] at h
  have e : (k:ℝ)⁻¹^3 / (1-(k:ℝ)⁻¹) ≤ (k:ℝ)⁻¹^3/(1/2) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  simp only [inv_pow] at e
  have u := mul_le_mul_of_nonneg_left (h.trans e) (abs_nonneg ((k:ℝ)*d/2))
  rw [← abs_mul, abs_of_nonneg (show 0 ≤ (k:ℝ)*d/2 by positivity)] at u
  unfold annealed deficit
  rw [show ((k-1:ℝ)/k) = 1-(k:ℝ)⁻¹ by field_simp]
  convert u using 1
  · congr 1
    field_simp; ring
  · field_simp

variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ} {p : ι → ℝ}

theorem annealed_limit (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) :
    Tendsto (fun i => r i*annealed (r i) (j i) - deficit (r i) (j i)/2) f (𝓝 0) := by
  have v := degree_small hr hj
  have w : Tendsto (fun i => r i*annealed (r i) (j i) - deficit (r i) (j i)/2 +
      ((j i:ℝ)/r i-2*log (r i))/4) f (𝓝 0) := by
    have n := v.neg
    rw [neg_zero] at n
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' n v ?_ ?_
    · filter_upwards [hr.eventually (eventually_ge_atTop 2)] with i k
      exact (abs_le.mp (annealed_error (d:=j i) (k:=r i) (by exact_mod_cast k))).1
    · filter_upwards [hr.eventually (eventually_ge_atTop 2)] with i k
      exact (abs_le.mp (annealed_error (d:=j i) (k:=r i) (by exact_mod_cast k))).2
  simpa only [zero_div,sub_zero,add_sub_cancel_right] using w.sub (hj.div_const 4)

theorem rate_expansion (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f) :
    Tendsto (fun i => r i*warningRate (r i) (j i) (p i) - (deficit (r i) (j i)-1)/2)
      f (𝓝 0) := by
  have g := ((rate_shift hr hj h).add (annealed_limit hr hj)).add_const (1/2)
  norm_num at g
  exact g.congr' (Eventually.of_forall fun i => by ring)

end Response.Regular
