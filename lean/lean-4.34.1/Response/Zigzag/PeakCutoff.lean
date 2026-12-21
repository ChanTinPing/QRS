module

public import Response.Zigzag.End
@[expose] public section
open Real Filter
open scoped Topology
noncomputable section
namespace Response.Zigzag
variable {u b s : ℕ → ℕ} {δ : ℝ}

def covers (u b s : ℕ → ℕ) (δ : ℝ) :=
  Tendsto (fun i => (s i:ℝ)*b i/u i) atTop (𝓝 δ)

theorem cutoff (h : Peak u b) (hd : 0 < δ) :
    covers u b (fun i => ⌊δ * u i / b i⌋₊) δ := by
  have he := h.little
  have hx : Tendsto (fun i => δ * (u i:ℝ)/b i) atTop atTop := by
    have h0 : Tendsto (fun i => (b i:ℝ)/u i) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨he,(h.small.div (OrderAt.base h.large)).pos⟩
    have hh := (tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop hd
    simpa only [Function.comp_def,inv_div,mul_div_assoc] using hh
  have hh := (tendsto_nat_floor_div_atTop.comp hx).mul_const δ
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [h.small.pos,(OrderAt.base h.large).pos] with i hi hj
  simp only [Function.comp_apply]
  field_simp

theorem covers.order (hs : covers u b s δ) (h : Peak u b) (hd : 0 < δ) :
    OrderAt u (fun i => (s i:ℝ)) 1 := by
  have hh := (OrderAt.times h.large hd hs).mul ((OrderAt.base h.large).div h.small)
  norm_num at hh
  apply hh.cong
  filter_upwards [h.small.pos,(OrderAt.base h.large).pos] with i hi hj
  field_simp

theorem OrderAt.grows {x : ℕ → ℝ} {a : ℝ} (h : OrderAt u x a)
    (hu : Tendsto u atTop atTop) (ha : 0 < a) : Tendsto x atTop atTop := by
  refine tendsto_atTop.2 fun r => ?_
  rcases lt_or_ge 0 r with hr|hr
  · exact ((OrderAt.fixed hu hr).smaller h hu ha).mono fun _ h' => h'.le
  exact h.pos.mono fun _ hp => hr.trans hp.le
end Response.Zigzag
