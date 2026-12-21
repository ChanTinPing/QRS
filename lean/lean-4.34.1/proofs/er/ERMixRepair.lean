module

public import ERMixedTransfer
public import ERMixLowScale
public import ERChartEndpoints
@[expose] public section

/-! The remaining inputs to all three graph conclusions are a
finite mixed-grid sign and the physical multiplier remainder. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter Response.ER Macro ReportFixed

variable {k : ℕ} {d : ℝ}

theorem stationary_of_mixed (w : Mixed.Scale k d) (hs : 0 < score k d)
    (mix : Chart.MixedGridSign w.hk d) : StationarySign w.pos w.hk := by
  intro P small _ _ μ bal hp
  have hn := mul_nonneg w.kp.le w.Lpos.le
  have lo : 1.9999*(k:ℝ)*Real.log k ≤ d := by linarith only [w.min,hn]
  have hi : d ≤ 2.0001*(k:ℝ)*Real.log k := by linarith only [w.hi,hn]
  by_cases low : Chart.Low μ
  · exact Chart.low_value w.hk w.pos w.hL lo hi small bal hp low
  by_cases high : Chart.High μ
  · exact Chart.high_value w.hk w.pos w.hL lo hi small bal hp high hs
  exact Chart.mixed_transfer w.pos w.hk mix bal small (Chart.score_phi w.hk small hs) low high

theorem consequences_of_mixed
    (res : ∀ᶠ k : ℕ in atTop, ∀ (d : ℝ) (w : Mixed.Scale k d), 0 < score k d →
      ∀ D, ∀ᶠ l in atTop, ResidualAt w.pos (population w.pos w.hk D l) (reversal w.pos w.hk D l))
    (mix : ∀ᶠ k : ℕ in atTop, ∀ (d : ℝ) (w : Mixed.Scale k d), 0 < score k d →
      Chart.MixedGridSign w.hk d) :
    largeColourThreshold ∧ (∀ᶠ k : ℕ in atTop,fixedSides k) ∧
      (∀ᶠ d : ℝ in atTop, ∃ k,location d k) := by
  apply consequences_of_raw_repair
  have hl : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [res,mix,eventually_ge_atTop 100000000000001,
    hl.eventually (eventually_ge_atTop 10000)] with k hr hm size hL
  intro d hw hs
  have w := Mixed.scale (by omega : 2 ≤ k) hL hw
  let : NeZero k := ⟨by omega⟩
  exact repair_of_stationary w.pos w.hk size (by linarith [w.hL]) hw
    (hr d w hs) (stationary_of_mixed w hs (hm d w hs))

#print axioms consequences_of_mixed
end Response.ERLower.WordKernel
