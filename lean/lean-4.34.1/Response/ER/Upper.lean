module

public import Response.ER.Decay
public import Response.ER.Discretize
@[expose] public section
open Real Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Response.ER
variable {k : ℕ} {d : ℝ}

theorem negative_exists (hk : 2 ≤ k) :
    {x : ℝ | 0 < x ∧ ∃ P, phi k x P < 0}.Nonempty := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl : 0 < -log (1-1/(k:ℝ)) := neg_pos.mpr (log_neg (base_pos hk) (by
    exact sub_lt_self _ (by positivity)))
  obtain ⟨x,hx⟩ := exists_gt (max 0 (2 * log k / -log (1-1/(k:ℝ))))
  have hd : 0 < x := (le_max_left _ _).trans_lt hx
  have ht := (div_lt_iff₀ hl).mp ((le_max_right _ _).trans_lt hx)
  refine ⟨x,hd,hard,?_⟩
  have he : phi k x hard = vertex k x hard + x/2 * energy k hard hard := by
    unfold phi energy
    rw [integral_neg,mul_neg,← sub_eq_add_neg]
    rfl
  have hv := (vertex_sandwich hk hd.le hard).2
  rw [he,hard_energy hk]
  rw [hard_energy hk] at hv
  linarith only [ht,hv]

/-- Finite-size exponential decay above the infimum over all probability
laws. The slack density and the fractional power are selected before n. -/
theorem above_exponential (hk : 2 ≤ k) (h : threshold k < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → colorProb k n d ≤ exp (d/2) * exp (-c)^n := by
  obtain ⟨x,⟨hx,P,hP⟩,hxd⟩ := exists_lt_of_csInf_lt (negative_exists hk) h
  obtain ⟨Q,⟨A⟩,hQ⟩ := atomic_negative hk hx.le P hP
  obtain ⟨m,hm⟩ := negative_rate hk hx.le A hQ
  refine ⟨-rate k x A m,neg_pos.mpr hm,?_⟩
  intro n hn
  rw [neg_neg]
  exact (color_anti k n hxd.le).trans ((finite_upper hk hx.le A m hn).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)))

/-- The ACG upper direction for the ordinary binomial graph. -/
theorem above_threshold (hk : 2 ≤ k) (h : threshold k < d) :
    Tendsto (fun n => colorProb k n d) atTop (𝓝 0) := by
  obtain ⟨c,hc,he⟩ := above_exponential hk h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).const_mul (exp (d/2))
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => (prob_bounds k n d).1)
    ((eventually_gt_atTop 0).mono he)
end Response.ER
