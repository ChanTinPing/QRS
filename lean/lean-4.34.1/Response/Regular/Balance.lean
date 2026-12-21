module

public import Response.Regular.MomentScale
public import Response.Regular.CentreLaw
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ} {p : ι → ℝ}

theorem plus_one_window (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) :
    Tendsto (fun i => ((j i+1:ℕ):ℝ)/r i - 2*log (r i)) f (𝓝 0) := by
  have g := hj.add (inverse_size hr)
  rw [add_zero] at g
  refine g.congr' (Eventually.of_forall fun i => ?_)
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem q_limit (hr : Tendsto r f atTop) (h : InBand r p f) :
    Tendsto (fun i => q (p i) (r i)) f (𝓝 1) := by
  have a := ((band_scaled hr h).mul (band_zero hr h)).const_sub 1
  rw [mul_zero,sub_zero] at a
  exact a.congr' (Eventually.of_forall fun i => by unfold q; ring)

theorem soft_limit (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f) :
    Tendsto (fun i => r i*(Y (p i) (r i) (j i)/Z (p i) (r i) (j i))) f (𝓝 (1/2)) := by
  have b := (scaled_Y hr hj h).div (scaled_Z hr hj h) (by norm_num)
  rw [div_one] at b
  refine b.congr' ?_
  filter_upwards [large_size hr] with i m
  have a : 0 < (r i:ℝ) := by linarith
  rw [Pi.div_apply,sq,mul_assoc,← mul_div_assoc, mul_div_mul_left _ _ a.ne']

theorem soft_zero (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f) :
    Tendsto (fun i => Y (p i) (r i) (j i)/Z (p i) (r i) (j i)) f (𝓝 0) := by
  have b := (soft_limit hr hj h).mul (inverse_size hr)
  rw [mul_zero] at b
  refine b.congr' ?_
  filter_upwards [large_size hr] with i m
  have a : 0 < (r i:ℝ) := by linarith
  simp only [mul_comm (r i:ℝ),mul_assoc,inv_mul_cancel₀ a.ne',mul_one]

def Balanced (k n : ℕ) (p : ℝ) : Prop :=
  (k:ℝ)*(p*(1-p)/q p k) ∈ Set.Icc (9/10:ℝ) (11/10) ∧
  (k:ℝ)*((1-k*p)/q p k) ∈ Set.Icc (9/20:ℝ) (11/20) ∧
  (1-Y p k n/Z p k n) ∈ Set.Icc (9/10:ℝ) (11/10) ∧
  (k:ℝ)*(Y p k n/Z p k n) ∈ Set.Icc (9/20:ℝ) (11/20)

theorem eventually_balanced (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f)
    (fp : ∀ᶠ i in f, (1-r i*p i)*Z (p i) (r i) (j i) = Y (p i) (r i) (j i)) :
    ∀ᶠ i in f, Balanced (r i) (j i+1) (p i) := by
  have b := q_limit hr h
  have c := ((band_scaled hr h).mul ((band_zero hr h).const_sub 1)).div b (by norm_num)
  have e := (wildcard_limit hr hj h fp).div b (by norm_num)
  have u := (soft_zero hr (plus_one_window hr hj) h).const_sub 1
  have v := soft_limit hr (plus_one_window hr hj) h
  norm_num at c e u
  filter_upwards [c.eventually (Icc_mem_nhds (by norm_num : (9/10:ℝ)<1) (by norm_num : (1:ℝ)<11/10)),
    e.eventually (Icc_mem_nhds (by norm_num : (9/20:ℝ)<1/2) (by norm_num : (1/2:ℝ)<11/20)),
    u.eventually (Icc_mem_nhds (by norm_num : (9/10:ℝ)<1) (by norm_num : (1:ℝ)<11/10)),
    v.eventually (Icc_mem_nhds (by norm_num : (9/20:ℝ)<1/2) (by norm_num : (1/2:ℝ)<11/20))]
    with i hc he hu hv
  unfold Balanced
  rw [← mul_div_assoc,← mul_assoc,← mul_div_assoc]
  exact ⟨hc,he,hu,hv⟩

end Response.Regular
