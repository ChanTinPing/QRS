module

public import Response.Regular.SelectedBounds
public import Response.Regular.RemainderCriterion
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem uniform_selected (C : ℝ) {t : ℝ} (ht : 0 < t) (hb : t ≤ 1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k n = Y p k n → SelectedBounds (Fin k) n p t := by
  have w := window_transfer C (fun k n p =>
    p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧ (1-k*p)*Z p k n = Y p k n)
    (fun k n p => PortCaps (Fin k) n p → SelectedBounds (Fin k) n p t) (by
      intro α f r j p hr hj g
      have h := band_of_interval hr (g.mono fun _ u => u.1)
      have fp := g.mono fun _ u => u.2
      have y := plus_one_window hr hj
      filter_upwards [hr.eventually (eventually_ge_atTop 16),(log_grows hr).eventually (eventually_ge_atTop 4),fp,
        (scaled_Z hr hj h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
        (band_scaled hr h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
        (wildcard_limit hr hj h fp).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
        (band_zero hr h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
        eventually_balanced hr hj h fp,
        (q_limit hr h).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
        (kernel_cap_limit hr h).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
        (scaled_Z hr y h).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
        (band_decay hr y h 1).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))]
        with i k l f' z a m v bl q₀ cap zm dec
      have u : 16 ≤ (r i:ℝ) := by exact_mod_cast k
      have h' : 0 < (r i:ℝ) := by linarith
      intro caps
      exact selected_bounds (Fintype.card_fin _) ht hb u l f' (pos_of_mul_pos_right z h'.le)
        (pos_of_mul_pos_right a h'.le) (sub_pos.mp (pos_of_mul_pos_right m h'.le)) v.le bl q₀.le cap.le
        caps zm.le (by simpa using dec.le))
  filter_upwards [w,uniform_caps C] with k u v
  exact fun n p h b g => u n p h ⟨b,g⟩ (v n p h b g)

end Response.Regular
