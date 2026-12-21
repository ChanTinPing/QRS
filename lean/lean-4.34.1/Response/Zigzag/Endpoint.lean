module

public import Response.Zigzag.Invert
public import Response.Zigzag.Upper
public import Response.Zigzag.Global
public import Response.Zigzag.Shift
@[expose] public section
open Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Tilt
variable {u b : ℕ → ℕ}

theorem endpoint (h : Peak u b) (hc : Comparison u b) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    LocalWindow u t := by
  intro s hs
  refine ⟨endpoint_upper ht h.large hs,?_⟩
  intro a
  have he : zig t = 1/2 := by rcases ht with rfl|rfl <;> norm_num [zig]
  rw [he]
  obtain ⟨v,hv,hc'⟩ := hc
  let r i := (u i:ℝ)^v
  let w i := (u i:ℝ)^((1:ℝ)/2-s)
  let R i := radius (u i) (b i) (r i) (w i)
  let k i := project (u i) (b i) (a i)
  have hr : OrderAt u r v := by simpa only [mul_one] using (OrderAt.base h.large).power v
  have hw : OrderAt u w (1/2-s) := by simpa only [mul_one] using (OrderAt.base h.large).power (1/2-s)
  have hk : ∀ᶠ i in atTop, Bracket (u i) (b i) (k i) := by
    filter_upwards [sizes h] with i hi using bracket hi.1 hi.2.1 _
  have hh := (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul
    (hr.add ((hw.add hr h.large).mul (slow h)) h.large)
  have hw' := windows h hk (fun i => 2*R i) (fun i => -R i) hh
    (by simp only [zero_add,add_zero,max_lt_iff]; constructor
        · exact hv
        exact ⟨by linarith,hv⟩)
  have hb := hw'.add hc'
  rw [zero_add] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · exact Eventually.of_forall fun i => prob_nonneg (n := u i)
      (fun x => x ∈ Set.Icc (a i) (a i + w i))
  filter_upwards [sizes h] with i hi
  exact invert hi.1 hi.2.1 hi.2.2 _ _ _

theorem left (hu : Tendsto u atTop atTop) (hp : Tendsto (phase ∘ u) atTop (𝓝 0))
    (hc : Comparison u fun i => cap (u i) - 1) : LocalWindow u 0 :=
  endpoint (peak_zero hu hp) hc (.inl rfl)

theorem right (hu : Tendsto u atTop atTop) (hp : Tendsto (phase ∘ u) atTop (𝓝 1))
    (hc : Comparison u (cap ∘ u)) : LocalWindow u 1 :=
  endpoint (peak_one hu hp) hc (.inr rfl)
end Response.Zigzag.Tilt
