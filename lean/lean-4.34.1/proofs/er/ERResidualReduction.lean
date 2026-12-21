module

public import ERMixRepair
public import ERMixSign
@[expose] public section

/-! The physical multiplier residual is the remaining hypothesis.
Neither the analytic sign nor a channel comparison is assumed. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter Response.ER Macro ReportFixed

theorem consequences_of_residual
    (res : ∀ᶠ k : ℕ in atTop, ∀ (d : ℝ) (w : Mixed.Scale k d), 0 < score k d →
      ∀ D, ∀ᶠ l in atTop, ResidualAt w.pos (population w.pos w.hk D l) (reversal w.pos w.hk D l)) :
    largeColourThreshold ∧ (∀ᶠ k : ℕ in atTop,fixedSides k) ∧
      (∀ᶠ d : ℝ in atTop, ∃ k,location d k) := by
  apply consequences_of_mixed res
  have hl : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop ((10:ℝ)^80))] with k hL
  exact fun _ w _ => Mixed.grid_sign w hL

#print axioms consequences_of_residual
end Response.ERLower.WordKernel
