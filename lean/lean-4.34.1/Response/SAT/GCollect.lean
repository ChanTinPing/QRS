module

public import Response.SAT.GRef
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open Green (unit amount charges priors planes samples Scene draw)
open Reflection
open ER (Law)
variable {ρ σ : Law} {A M N : ChannelLaw}

theorem model_nn {a b x y : ℝ} (ha : a ∈ Green.unit) (hb : b ∈ Green.unit)
    (hx : x ∈ Green.unit) (hy : y ∈ Green.unit) (o : Bool) :
    0 ≤ (Green.model o a b).eval x y := by
  have hh := ha.1
  have hi := hb.1
  have hj := hx.1
  have hk := hy.1
  have hl := sub_nonneg.mpr hb.2
  have hm := sub_nonneg.mpr ((mul_le_of_le_one_left hk ha.2).trans hy.2)
  cases o <;> simp only [Green.model,Green.Coeff.eval,Green.plane,ite_true,
    Bool.false_eq_true,ite_false]
  · positivity
  nlinarith only [mul_nonneg hh hk,mul_nonneg (mul_nonneg hi hj) hm]

theorem amount_nn (o : Bool) (z : Scene State) {r : ℝ × ℝ}
    (h : r.1 ∈ Green.unit ∧ r.2 ∈ Green.unit) : 0 ≤ amount o z r := by
  apply div_nonneg
  · have hp := (Green.range z.2.1.2.property h.1).1
    have hq := (Green.range z.2.2.2.property h.2).1
    apply mul_nonneg hp
    apply mul_nonneg hq
    apply div_nonneg (by positivity)
    exact pow_nonneg (model_nn z.1.1.2.property z.1.2.2.property h.1 h.2 o) _
  exact model_nn z.1.1.1.property z.1.2.1.property z.2.1.1.property z.2.2.1.property o

theorem amount_meas (o : Bool) : Measurable (Function.uncurry (amount o)) := by
  unfold Function.uncurry
  cases o <;> simp only [amount,Green.density,Green.bend,Green.kernel,
    priors,planes,Green.model,Green.Coeff.eval,Green.plane,ite_true,Bool.false_eq_true,
    ite_false] <;> fun_prop

theorem pay_int (o : Bool) (ha : Calibrated ρ A) (hm : Calibrated σ M)
    (hn : Calibrated σ N) (hr : safe ρ) (hs : safe σ)
    (hb : ∀ᵐ p ∂M.toMeasure, End.bit p.2.val) :
    Integrable (Function.uncurry (amount o)) ((draw (coupled A A) N N).prod samples) := by
  have : IsFiniteMeasure samples := by unfold samples; infer_instance
  refine (integrable_prod_iff (amount_meas o).aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall fun z => (charges o z).1,?_⟩
  apply (Green.signal o ha hm hn hr hs hb).1.congr
  filter_upwards with z
  rw [← (charges o z).2]
  apply integral_congr_ae
  filter_upwards [Green.ae_samples] with r hh
  exact (Real.norm_of_nonneg (amount_nn o z
    ⟨Set.Ioc_subset_Icc_self hh.1,Set.Ioc_subset_Icc_self hh.2⟩)).symm

end Response.SAT.Frame