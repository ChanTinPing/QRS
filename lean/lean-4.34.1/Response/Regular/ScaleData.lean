module

public import Response.Regular.UniformSelected
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def ScaleData (C : Type*) [Fintype C] (d : ℕ) (p : ℝ) :=
  let k := Fintype.card C
  4 ≤ log k ∧ (q p k/(1-p)^2)^2 ≤ 2 ∧
    1/2 ≤ k*Z p k (d+1) ∧ (k:ℝ)^2*(1-p)^(d+1) ≤ 2

theorem uniform_scale_data (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) → ScaleData (Fin k) n p := by
  refine window_transfer C (fun k _ p => p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)))
    (fun k n p => ScaleData (Fin k) n p) ?_
  intro α f r j p hr hj g
  have h := band_of_interval hr g
  have y := plus_one_window hr hj
  filter_upwards [(log_grows hr).eventually (eventually_ge_atTop 4),
    (kernel_cap_limit hr h).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    (scaled_Z hr y h).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
    (band_decay hr y h 1).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))]
    with i l cap zm dec
  simp only [ScaleData,Fintype.card_fin]
  exact ⟨l,cap.le,zm.le,by simpa using dec.le⟩

end Response.Regular
