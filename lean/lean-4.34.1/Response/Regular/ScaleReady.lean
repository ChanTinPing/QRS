module

public import Response.Regular.PenaltyScale
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def ScaleReady (k d : ℕ) (η t : ℝ) : Prop :=
  let s := (d:ℝ) * (8*cellScale k η / 2 + rarePenalty (minimumMass k) (rareCut k))
  s*544 ≤ 1/4 ∧ s*15000000 ≤ d*t/24

theorem scale_ready {k d : ℕ} {η t : ℝ} (hk : 5 ≤ (k:ℝ)) (l : 1 ≤ log k)
    (he : 0 < η) (e : η ≤ 1/1000000)
    (dh : (d:ℝ)/(k*log k) ≤ 3)
    (large : 150000 ≤ (d:ℝ)*t)
    (tail : log k^2 / (k:ℝ) ≤ 1/20000000) :
    ScaleReady k d η t := by
  have p : 0 < (k:ℝ) := by linarith
  have u : 0 < log k := by linarith
  have w := mul_le_mul_of_nonneg_left (penalty_scale hk l) (Nat.cast_nonneg (α:=ℝ) d)
  have g : (d:ℝ)*(8*cellScale k η/2 + rarePenalty (minimumMass k) (rareCut k)) ≤
      48*η+4608*(log k^2/(k:ℝ)) := by
    rw [mul_add]
    refine add_le_add ?_ (w.trans ?_)
    · unfold cellScale
      rw [div_le_iff₀ (by positivity)] at dh
      field_simp
      nlinarith
    · rw [div_le_iff₀ (by positivity)] at dh
      field_simp
      nlinarith
  unfold ScaleReady
  dsimp only
  constructor <;> linarith only [g,e,tail,large]

theorem ready_limit {ι : Type*} {f : Filter ι} {r j : ι → ℕ}
    {η t : ℝ} (he : 0 < η) (e : η ≤ 1/1000000) (ht : 0 < t)
    (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) :
    ∀ᶠ i in f, ScaleReady (r i) (j i+1) η t := by
  have q := degree_ratio hr (plus_one_window hr hj)
  filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hr).eventually
    (eventually_ge_atTop 5),((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hr).eventually
    (eventually_ge_atTop (150000/t)),(log_grows hr).eventually (eventually_ge_atTop 1),
    q.eventually (lt_mem_nhds (by norm_num : (1:ℝ)<2)),
    q.eventually (gt_mem_nhds (by norm_num : (2:ℝ)<3)),
    (log_sq_small hr).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/20000000))]
    with i k a l b c s
  refine scale_ready k l he e c.le ?_ s.le
  change 150000/t ≤ (r i:ℝ) at a
  change 5 ≤ (r i:ℝ) at k
  have hp : 0 < (r i:ℝ) := by linarith
  have hl : 0 < log (r i) := by linarith
  rw [lt_div_iff₀ (by positivity)] at b
  apply (div_le_iff₀ ht).mp
  exact a.trans (by nlinarith)

end Response.Regular
