module

public import Response.Zigzag.Sum
public import Response.Zigzag.Cross
@[expose] public section
open Real Filter
open scoped Topology
noncomputable section
namespace Response.Zigzag

structure Peak (u b : ℕ → ℕ) (a : ℝ := 1) : Prop where
  large : Tendsto u atTop atTop
  size : Tendsto (fun i => (b i:ℝ) / log (u i)) atTop (𝓝 (2/log 2))
  amount : OrderAt u (fun i => expected (u i) (b i)) a

namespace Peak
variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)
include h

theorem big : Tendsto (fun i => (b i:ℝ)) atTop atTop := by
  have hl := large_log.comp h.large
  have ha := h.size.pos_mul_atTop (div_pos (by norm_num) base_pos) hl
  apply ha.congr'
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_cancel₀ _ hi.ne'

theorem small : OrderAt u (fun i => (b i:ℝ)) 0 := by
  have h1 := h.big.eventually (eventually_gt_atTop 0)
  refine ⟨h1,?_⟩
  have hh := (log_ratio.comp h.big).mul h.size
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [h1] with i hi
  exact div_mul_div_cancel₀ hi.ne'

theorem little : Tendsto (fun i => (b i:ℝ)/u i) atTop (𝓝 0) :=
  (h.small.div (OrderAt.base h.large)).zero h.large (by norm_num)

theorem lt : ∀ᶠ i in atTop, b i < u i := by
  filter_upwards [h.small.smaller (OrderAt.base h.large) h.large zero_lt_one] with i hi
  exact_mod_cast hi

theorem denominator : OrderAt u (fun i => ((u i + 1 - b i : ℕ):ℝ)) 1 := by
  have hh := (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp h.large))
  have hg := hh.sub h.little
  simp only [add_zero,sub_zero] at hg
  have ht := (OrderAt.base h.large).mul (OrderAt.times h.large zero_lt_one hg)
  rw [add_zero] at ht
  apply ht.cong
  filter_upwards [h.lt] with i hi
  have he : 0 < (u i:ℝ) := by exact_mod_cast (show 0 < u i by omega)
  rw [Nat.cast_sub (by omega : b i ≤ u i+1),Nat.cast_add,Nat.cast_one]
  simp only [Function.comp_apply]
  field_simp

theorem dyadic : OrderAt u (fun i => (2:ℝ)^(b i)) 2 := by
  refine ⟨Eventually.of_forall fun _ => by positivity,?_⟩
  have hh := h.size.mul_const (log 2)
  rw [div_mul_cancel₀ _ base_pos.ne'] at hh
  apply hh.congr
  intro i
  rw [log_pow,div_mul_eq_mul_div]
end Peak
end Response.Zigzag
