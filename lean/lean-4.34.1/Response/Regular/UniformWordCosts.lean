module

public import Response.Regular.FiniteWordCosts
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem uniform_word_costs (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k n = Y p k n → WordCosts (Fin k) n p := by
  have w := window_transfer C (fun k n p =>
    p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧ (1-k*p)*Z p k n = Y p k n)
    (fun k n p => WordCosts (Fin k) n p) (by
      intro α f r j p hr hj g
      have h := band_of_interval hr (g.mono fun _ u => u.1)
      have fp := g.mono fun _ u => u.2
      have y := plus_one_window hr hj
      filter_upwards [hr.eventually (eventually_ge_atTop 5),
        (log_grows hr).eventually (eventually_ge_atTop 4),
        (scaled_Z hr hj h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
        (band_scaled hr h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
        (wildcard_limit hr hj h fp).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
        (band_zero hr h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
        eventually_balanced hr hj h fp,
        (kernel_cap_limit hr h).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
        (degree_ratio hr y).eventually (lt_mem_nhds (by norm_num : (1:ℝ)<2)),fp,
        comparison_limit hr hj (g.mono fun _ u => u.1) fp,
        squares_limit (by norm_num : (0:ℝ)<1) hr hj (g.mono fun _ u => u.1) fp]
        with i k l z a m v bl cap t x comp sq
      have u : 5 ≤ (r i:ℝ) := by exact_mod_cast k
      have h' : 0 < (r i:ℝ) := by linarith
      have j' : 0 < log (r i) := by linarith
      refine finite_word_costs (Fintype.card_fin _) u l ?_ (pos_of_mul_pos_right a h'.le)
        (sub_pos.mp (pos_of_mul_pos_right m h'.le)) v x (pos_of_mul_pos_right z h'.le) bl cap.le comp sq
      rw [lt_div_iff₀ (by positivity)] at t
      nlinarith only [l,t,h'])
  exact w.mono fun _ v n p h b g => v n p h ⟨b,g⟩

end Response.Regular
