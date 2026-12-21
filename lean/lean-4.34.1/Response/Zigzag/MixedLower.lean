module

public import Response.Zigzag.Trim
public import Response.Zigzag.MixWindows
@[expose] public section
open Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Tilt
variable {u b m : ℕ → ℕ} {p : ℝ}

theorem mix_sizes (h : Peak u b p) (hm : ∀ᶠ i in atTop, m i ≤ stopAt (u i) (b i)) :
    ∀ᶠ i in atTop, 0 < u i ∧ 50 ≤ b i ∧ 8*b i ≤ u i ∧ 20*m i*(b i + 1) ≤ u i := by
  obtain ⟨_,_,_,_,hs⟩ := h.stock
  filter_upwards [h.large.eventually (eventually_gt_atTop 0), h.big.eventually
    (eventually_ge_atTop 50),h.little.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    hm,hs] with i hn hb hi hm' hs'
  have ht : 0 < (u i:ℝ) := by positivity
  rw [div_lt_iff₀ ht] at hi
  have hb' : 50 ≤ b i := by exact_mod_cast hb
  refine ⟨hn,hb',by exact_mod_cast (show 8*(b i:ℝ) ≤ u i by linarith),?_⟩
  have hu : m i ≤ m i * b i := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith [hs'.1,Nat.mul_le_mul_right (b i) hm']

theorem mix_lower (h : Peak u b p) (hp : 1 ≤ p) (hp' : p ≤ 3/2)
    (hm : ∀ᶠ i in atTop, m i ≤ stopAt (u i) (b i))
    (hc : MixedComparison u b m p) {s : ℝ} (hs : 0 < s) (a : ℕ → ℝ) :
    Tendsto (fun i => prob (u i) (fun x => x ∈ Set.Icc (a i) (a i + (u i:ℝ)^(1-p/2-s)))) atTop (𝓝 0) := by
  obtain ⟨v,hv,hc'⟩ := hc
  let r i := (u i:ℝ)^v
  let w i := (u i:ℝ)^(1-p/2-s)
  let R i := radius (u i) (b i) (r i) (w i)
  let k i := trim (u i) (b i) (a i)
  have hr : OrderAt u r v := by simpa only [mul_one] using (OrderAt.base h.large).power v
  have hw : OrderAt u w (1-p/2-s) := by simpa only [mul_one] using (OrderAt.base h.large).power (1-p/2-s)
  have hk : ∀ᶠ i in atTop, narrow (u i) (b i) (k i) := by
    filter_upwards [mix_sizes h hm] with i hi using trim_ok hi.1 hi.2.1 _
  have hh := (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul
    (hr.add ((hw.add hr h.large).mul (slow h)) h.large)
  have hw' := mix_windows h hp hp' hm hk (fun i => 2*R i) (fun i => -R i) hh
    (by simp only [zero_add,add_zero,max_lt_iff]; constructor
        · exact hv
        exact ⟨by linarith,hv⟩)
  have hb := hw'.add hc'
  rw [zero_add] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · exact Eventually.of_forall fun i => prob_nonneg (n := u i)
      (fun x => x ∈ Set.Icc (a i) (a i + w i))
  filter_upwards [mix_sizes h hm] with i hi
  exact invert_mix hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 _ _ _

end Response.Zigzag.Tilt
#print axioms Response.Zigzag.Tilt.mix_lower
