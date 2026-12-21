module

public import Response.Regular.CappedCriterion
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ} {p : ι → ℝ}

theorem capped_limit {η t : ℝ} (he : 0 < η) (e : η ≤ 1/1000000)
    (ht : 0 < t) (hb : t ≤ 1/2)
    (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0))
    (band : ∀ᶠ i in f, p i ∈ Set.Icc (endpoint (r i) (3/5)) (endpoint (r i) (2/5)))
    (fp : ∀ᶠ i in f, (1-r i*p i)*Z (p i) (r i) (j i) = Y (p i) (r i) (j i)) :
    ∀ᶠ i in f, CapsReady (Fin (r i)) (j i) (p i) → CappedCriterion (Fin (r i)) (j i) (p i) η t := by
  have h := band_of_interval hr band
  have z := scaled_Z hr hj h
  filter_upwards [hr.eventually (eventually_ge_atTop 5),(log_grows hr).eventually
    (eventually_ge_atTop 1),fp,z.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
    (band_scaled hr h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
    (wildcard_limit hr hj h fp).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (band_zero hr h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_balanced hr hj h fp,
    (q_limit hr h).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
    (kernel_cap_limit hr h).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    comparison_limit hr hj band fp,squares_limit he hr hj band fp,ready_limit he e ht hr hj]
    with i k l g b a m w bl q₀ q₁ comp sq rd
  have u : 5 ≤ (r i:ℝ) := by exact_mod_cast k
  have v : 0 < (r i:ℝ) := by linarith
  exact specialize_capped (Fintype.card_fin _) he ht hb u l g (pos_of_mul_pos_right b v.le)
    (pos_of_mul_pos_right a v.le) (sub_pos.mp (pos_of_mul_pos_right m v.le))
    w bl q₀.le q₁.le comp sq rd

/-- Reduces the low-overlap uniqueness problem to one explicit local bound.
The local bound itself remains a separate theorem to prove. -/
theorem uniform_capped (C : ℝ) {η t : ℝ} (he : 0 < η) (e : η ≤ 1/1000000)
    (ht : 0 < t) (hb : t ≤ 1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k n = Y p k n → CappedCriterion (Fin k) n p η t := by
  have w := window_transfer C (fun k n p =>
    p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧ (1-k*p)*Z p k n = Y p k n)
    (fun k n p => CapsReady (Fin k) n p → CappedCriterion (Fin k) n p η t) (fun hr hj h =>
      capped_limit he e ht hb hr hj (h.mono fun _ g => g.1) (h.mono fun _ g => g.2))
  filter_upwards [w,uniform_joint_caps C] with k u v
  exact fun n p h b g => u n p h ⟨b,g⟩ (v n p h b g)

end Response.Regular
