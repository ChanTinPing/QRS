module

public import Response.Regular.PortSquares
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ} {p : ι → ℝ}

theorem squares_limit {η : ℝ} (e : 0 < η) (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0))
    (band : ∀ᶠ i in f, p i ∈ Set.Icc (endpoint (r i) (3/5)) (endpoint (r i) (2/5)))
    (fp : ∀ᶠ i in f, (1-r i*p i)*Z (p i) (r i) (j i) = Y (p i) (r i) (j i)) :
    ∀ᶠ i in f, PortSquares (Fin (r i)) (j i) (p i) η := by
  have h := band_of_interval hr band
  have z := scaled_Z hr hj h
  filter_upwards [hr.eventually (eventually_ge_atTop 2),(log_grows hr).eventually (eventually_ge_atTop 4),fp,
    z.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
    (band_scaled hr h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
    (wildcard_limit hr hj h fp).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (band_zero hr h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_balanced hr hj h fp,
    (log_sq_small hr).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1^2)),
    (log_sq_small hr).eventually (gt_mem_nhds (pow_pos e 2)),
    (kernel_cap_limit hr h).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))]
    with i k l g b a m t bl h₁ h₂ h₃
  have u : 2 ≤ (r i:ℝ) := by exact_mod_cast k
  have v : 0 < (r i:ℝ) := by linarith
  exact derive_squares (Fintype.card_fin _) u l g (pos_of_mul_pos_right b v.le)
    (pos_of_mul_pos_right a v.le) (sub_pos.mp (pos_of_mul_pos_right m v.le))
    t bl e h₁.le h₂.le h₃.le

theorem uniform_squares (C : ℝ) {η : ℝ} (e : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k n = Y p k n → PortSquares (Fin k) n p η := by
  have w := window_transfer C (fun k n p =>
    p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧ (1-k*p)*Z p k n = Y p k n)
    (fun k n p => PortSquares (Fin k) n p η) (fun hr hj h =>
      squares_limit e hr hj (h.mono fun _ g => g.1) (h.mono fun _ g => g.2))
  exact w.mono fun _ e n p h b g => e n p h ⟨b,g⟩

end Response.Regular
