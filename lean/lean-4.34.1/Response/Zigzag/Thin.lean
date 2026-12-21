module

public import Response.Zigzag.First
public import Response.Zigzag.PeakCutoff
@[expose] public section
open Real Filter
open scoped Topology
noncomputable section
namespace Response.Zigzag
variable {u b s : ℕ → ℕ} {δ : ℝ}
theorem covers.negative (hs : covers u b s δ) (h : Peak u b) (hd : 0 < δ) :
    Tendsto (fun i => slope (u i) (b i) (s i) / log (u i)) atTop (𝓝 (-δ/log 2)) := by
  have he := h.amount.rate.sub (hs.order h hd).rate
  have hi := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (large_log.comp h.large)
  have ht := (he.add hi).sub ((h.size.mul (hs.sub h.little)).div_const 2)
  rw [show (1:ℝ)-1 + 0 - (2/log 2 * (δ-0))/2 = -δ/log 2 by ring] at ht
  apply ht.congr
  intro i
  simp only [Function.comp_apply,slope]
  ring

theorem covers.rare (hs : covers u b s δ) (h : Peak u b) (hd : 0 < δ) :
    Tendsto (fun i => fraction (accident (u i) (b i) (s i))) atTop (𝓝 0) := by
  have he := (hs.order h hd).grows h.large zero_lt_one
  have hv := (hs.negative h hd).neg_mul_atTop (div_neg_of_neg_of_pos (neg_neg_of_pos hd) base_pos)
    (large_log.comp h.large)
  have hz : Tendsto (fun i => slope (u i) (b i) (s i)) atTop atBot := by
    apply hv.congr'
    filter_upwards [(large_log.comp h.large).eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ hi.ne'
  have hu := Real.tendsto_exp_atBot.comp (he.atTop_mul_atBot₀ hz)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => by unfold fraction; positivity
  filter_upwards [h.lt,h.big.eventually (eventually_gt_atTop 0),
    he.eventually (eventually_ge_atTop 1)] with i hi hb hi'
  exact packing_bound (Nat.zero_lt_of_lt hi) (by exact_mod_cast hb) hi.le (by exact_mod_cast hi')

theorem Peak.sparse (h : Peak u b) (hd : 0 < δ) :
    Tendsto (fun i => fraction (accident (u i) (b i) ⌊δ*u i/b i⌋₊)) atTop (𝓝 0) :=
  (cutoff h hd).rare h hd
end Response.Zigzag
