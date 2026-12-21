module

public import Response.SAT.Node
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law UnitInterval)
variable {ρ σ : Law} {μ ν : ChannelLaw}

theorem likelihood (hm : Calibrated ρ μ) (hn : Calibrated σ ν)
    (h : ∀ᵐ p ∂independent ρ σ, 0 < applyVal alive p)
    {g : Input → ℝ} (hg : Measurable g) :
    (∫ p, like p * g (before p) ∂coupled μ ν) = ∫ p, g p ∂independent ρ σ := by
  have hw : Measurable (applyVal alive) := (continuous_subtypeVal.comp alive_cont).measurable
  have he := projection hm hn alive_cont alive_affine (hg.div hw)
  simp only [like,Pi.div_apply,div_mul_eq_mul_div,← mul_div_assoc] at he ⊢
  apply he.trans
  apply integral_congr_ae
  filter_upwards [h] with p hp
  field_simp

theorem likelihood_force (hm : Calibrated ρ μ) (hn : Calibrated σ ν)
    {g : Input → ℝ} (hg : Measurable g) :
    (∫ p, like p * ((Function.uncurry report (after p)).val * g (before p)) ∂coupled μ ν) =
      ∫ p, (Function.uncurry report p).val * g p ∂independent ρ σ := by
  have hw : Measurable (applyVal alive) := (continuous_subtypeVal.comp alive_cont).measurable
  have he := projection hm hn fires_cont fires_affine (hg.div hw)
  have hh (p : Input × Input) : like p * ((Function.uncurry report (after p)).val * g (before p)) =
      applyVal fires (after p) * (g (before p) / applyVal alive (before p)) := by
    rw [like,div_mul_eq_mul_div,← mul_assoc]
    have hx : applyVal alive (after p) * (Function.uncurry report (after p)).val =
        applyVal fires (after p) := cancel (after p).1.property (after p).2.property.1
    rw [hx,mul_div_assoc]
  simp only [hh]
  apply he.trans
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => by
    change force p.1.val p.2.val * (g p / W p.1.val p.2.val) = update p.1.val p.2.val * g p
    unfold update; ring)
end Response.SAT
