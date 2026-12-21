module

public import Response.Regular.DerivativeEstimate
public import Response.Regular.PointwiseCriterion
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem uniform_derivative (C : ℝ) {t A : ℝ} (ht : 0 < t) (hb : t ≤ 1/2) (ha : 20000000 ≤ A) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k n = Y p k n → DerivativeEstimate (Fin k) n p t A := by
  have w := window_transfer C (fun k n p =>
    p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧ (1-k*p)*Z p k n = Y p k n)
    (fun k n p => CapsReady (Fin k) n p → DerivativeEstimate (Fin k) n p t A) (by
      intro α f r j p hr hj g
      have h := band_of_interval hr (g.mono fun _ u => u.1)
      have fp := g.mono fun _ u => u.2
      filter_upwards [hr.eventually (eventually_ge_atTop 16),
        (log_grows hr).eventually (eventually_ge_atTop 4),fp,
        (scaled_Z hr hj h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
        (band_scaled hr h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
        (wildcard_limit hr hj h fp).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
        (band_zero hr h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
        eventually_balanced hr hj h fp,
        (q_limit hr h).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
        (kernel_cap_limit hr h).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
        (degree_ratio hr (plus_one_window hr hj)).eventually (gt_mem_nhds (by norm_num : (2:ℝ)<4))]
        with i k l f' z a m v bl q₀ cap d
      have u : 16 ≤ (r i:ℝ) := by exact_mod_cast k
      have h' : 0 < (r i:ℝ) := by linarith
      have j' : 0 < log (r i) := by linarith
      refine derivative_estimate (Fintype.card_fin _) ha ht hb u l ?_ f' (pos_of_mul_pos_right z h'.le)
        (pos_of_mul_pos_right a h'.le) (sub_pos.mp (pos_of_mul_pos_right m h'.le)) v bl q₀.le cap.le
      rw [div_lt_iff₀ (by positivity)] at d
      linarith only [d])
  filter_upwards [w,uniform_joint_caps C] with k u v
  exact fun n p h b g => u n p h ⟨b,g⟩ (v n p h b g)

end Response.Regular
