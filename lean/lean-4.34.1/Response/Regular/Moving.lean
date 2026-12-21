module

public import Response.Regular.Band
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular
variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ} {p : ι → ℝ}

theorem moving_terms (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (band : InBand r p f) :
    Tendsto (fun i => r i * term₁ (p i) (r i) (j i)) f (𝓝 1) ∧
    Tendsto (fun i => (r i:ℝ)^2 * term₂ (p i) (r i) (j i)) f (𝓝 (1/2)) ∧
    Tendsto (fun i => (r i:ℝ)^2 * term₃ (p i) (r i) (j i)) f (𝓝 0) := by
  have a := inverse_size hr
  refine ⟨?_,?_,?_⟩
  · refine (band_decay hr hj band 1).congr' ?_
    filter_upwards with i
    norm_num [term₁]
    ring
  · have h := (((a.const_sub 1).mul (band_decay hr hj band 2))).div_const 2
    norm_num at h
    refine h.congr' ?_
    filter_upwards [large_size hr] with i p
    have b : 0 < (r i:ℝ) := by linarith
    simp only [term₂]
    field_simp
  · have h := (((a.mul (a.const_sub 1)).mul ((a.const_mul 2).const_sub 1)).mul
      (band_decay hr hj band 3)).div_const 6
    norm_num at h
    refine h.congr' ?_
    filter_upwards [large_size hr] with i p
    have b : 0 < (r i:ℝ) := by linarith
    simp only [term₃]
    field_simp

theorem band_admissible (hr : Tendsto r f atTop) (h : InBand r p f) :
    ∀ᶠ i in f, 0 ≤ p i ∧ (r i:ℝ)*p i ≤ 1 := by
  filter_upwards [h,(band_scaled hr h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with i g u
  exact ⟨(pos_of_mul_pos_right u (Nat.cast_nonneg _)).le,sub_nonneg.mp g.1⟩

theorem moving_loss (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f) :
    Tendsto (fun i => (r i:ℝ)^2*(term₁ (p i) (r i) (j i)-Z (p i) (r i) (j i))) f
      (𝓝 (1/2)) := by
  obtain ⟨_,b,c⟩ := moving_terms hr hj h
  have a := b.sub c
  rw [sub_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_
  · filter_upwards [band_admissible hr h] with i g
    linarith only [mul_le_mul_of_nonneg_left (Z_third g.1 _ (j i) g.2) (sq_nonneg (r i:ℝ))]
  · filter_upwards [band_admissible hr h] with i g
    linarith only [mul_le_mul_of_nonneg_left (Z_bounds g.1 _ (j i) g.2).1 (sq_nonneg (r i:ℝ))]

theorem scaled_Z (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f) :
    Tendsto (fun i => (r i:ℝ)*Z (p i) (r i) (j i)) f (𝓝 1) := by
  have g := (moving_terms hr hj h).1.sub ((moving_loss hr hj h).mul (inverse_size hr))
  norm_num at g
  refine g.congr' ?_
  filter_upwards [large_size hr] with i u
  have a : 0 < (r i:ℝ) := by linarith
  field_simp
  ring

theorem scaled_Y (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f) :
    Tendsto (fun i => (r i:ℝ)^2*Y (p i) (r i) (j i)) f (𝓝 (1/2)) := by
  obtain ⟨_,b,c⟩ := moving_terms hr hj h
  have a := b.sub (c.const_mul 2)
  rw [mul_zero,sub_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_
  · filter_upwards [band_admissible hr h] with i g
    linarith only [mul_le_mul_of_nonneg_left (Y_bounds g.1 _ (j i) g.2).1 (sq_nonneg (r i:ℝ))]
  · filter_upwards [band_admissible hr h] with i g
    exact mul_le_mul_of_nonneg_left (Y_bounds g.1 _ (j i) g.2).2 (sq_nonneg (r i:ℝ))

theorem wildcard_limit (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f)
    (fp : ∀ᶠ i in f, (1-r i*p i)*Z (p i) (r i) (j i) = Y (p i) (r i) (j i)) :
    Tendsto (fun i => r i*(1-r i*p i)) f (𝓝 (1/2)) := by
  have z := scaled_Z hr hj h
  have b := (scaled_Y hr hj h).div z (by norm_num)
  rw [div_one] at b
  refine b.congr' ?_
  filter_upwards [fp,z.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with i e u
  rw [Pi.div_apply,div_eq_iff u.ne',← e]
  ring

end Response.Regular
