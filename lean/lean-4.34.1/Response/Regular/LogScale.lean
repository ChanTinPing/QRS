module

public import Response.Regular.Balance
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular
variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ} {p : ι → ℝ}

theorem log_grows (hr : Tendsto r f atTop) :
    Tendsto (fun i => log (r i)) f atTop :=
  tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hr)

theorem degree_ratio (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) :
    Tendsto (fun i => (j i:ℝ)/(r i*log (r i))) f (𝓝 2) := by
  have u := (hj.mul (log_grows hr).inv_tendsto_atTop).add_const 2
  norm_num at u
  refine u.congr' ?_
  filter_upwards [large_size hr] with i e
  have a : 0 < (r i:ℝ) := by linarith
  have b := log_pos e
  field_simp
  ring

theorem quarter_log (hr : Tendsto r f atTop) :
    Tendsto (fun i => log (r i)/exp (log (r i)/4)) f (𝓝 0) := by
  have u := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hr)
  refine u.congr' ?_
  filter_upwards [large_size hr] with i k
  simp only [Function.comp_apply, Real.rpow_def_of_pos (show 0 < (r i:ℝ) by linarith)]
  ring

theorem moment_normalized (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f)
    (n : ∀ᶠ i in f, 2 ≤ j i) :
    Tendsto (fun i => r i*firstBound (r i) (j i) (p i)/log (r i)) f (𝓝 2) ∧
    Tendsto (fun i => (r i:ℝ)^2*secondBound (r i) (j i) (p i)/log (r i)^2) f (𝓝 4) := by
  obtain ⟨m,b⟩ := moment_limits hr hj h n
  have e := degree_ratio hr hj
  constructor
  · have t := m.mul e
    norm_num at t
    refine t.congr' ?_
    filter_upwards [large_size hr,n] with i l a
    have x : 0 < (r i:ℝ) := by linarith
    have y : 0 < (j i:ℝ) := by exact_mod_cast (by omega : 0 < j i)
    field_simp
  · have t := b.mul (e.pow 2)
    norm_num at t
    refine t.congr' ?_
    filter_upwards [large_size hr,n] with i l a
    have x : 0 < (r i:ℝ) := by linarith
    have y : 0 < (j i:ℝ) := by exact_mod_cast (by omega : 0 < j i)
    field_simp

end Response.Regular
