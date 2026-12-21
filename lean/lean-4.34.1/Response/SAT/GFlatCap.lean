module

public import Response.SAT.Density
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
variable {ρ : Law} {ν : ChannelLaw}

/-- Charge an inverse moment only to the scalar output, before any extra-list tilt. -/

def sqPrice (z : Input × Input) :=
  applyVal mult (after z) * reciprocal (before z).2 ^ 2

theorem integrable_weight {X : Type} [MeasurableSpace X] (P : Measure X)
    {u : X → ℝ} (hu : Measurable u) (hn : ∀ x, 0 ≤ u x) (f : X → ℝ) :
    Integrable f (byWeight P u) ↔ Integrable (fun x => u x * f x) P := by
  unfold byWeight
  rw [integrable_withDensity_iff_integrable_smul' hu.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

theorem sq_price_integrable (h : Calibrated ρ ν) (hr : safe ρ) :
    Integrable sqPrice (coupled ν ν) := by
  let u := applyVal mult
  let g := fun p : Input => reciprocal p.2 ^ 2
  have hu : Measurable u := continuous_subtypeVal.measurable.comp mult_cont.measurable
  have hu' (p : Input) : 0 ≤ u p := (mult p.1 p.2).property.1
  have hg : Measurable g := (reciprocal_meas.comp measurable_snd).pow_const _
  have hb : Measurable before := by unfold before; fun_prop
  have ha : Measurable after := by unfold after; fun_prop
  have hi : Integrable g (byWeight (independent ρ ρ) u) := by
    rw [integrable_weight _ hu hu']
    refine (Integrable.mul_prod (compact_int continuous_subtypeVal) hr.2).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hr.1] with p hp
    change p.1.val*p.2.val⁻¹ = p.1.val*p.2.val*(p.2.val⁻¹)^2
    field_simp
  rw [← weighted_push h h mult_cont mult_affine,
    integrable_map_measure hg.aestronglyMeasurable hb.aemeasurable,
    integrable_weight _ (hu.comp ha) (fun p => hu' (after p))] at hi
  exact hi

theorem sq_price (hr : Regular ρ) (hn : Calibrated ρ ν) (d : ℝ) :
    (∫ z, sqPrice z ∂coupled (armPair d ν) (armPair d ν)) ≤
      ∫ x, (1-x.val)⁻¹ ∂(scalar d ρ).toMeasure := by
  let P := armPrior d ρ
  have hs : safe P := hr.safe_arm d
  have hg : Measurable (fun p : Input => reciprocal p.2 ^ 2) :=
    (reciprocal_meas.comp measurable_snd).pow_const _
  rw [show sqPrice = (fun z => applyVal mult (after z) * reciprocal (before z).2 ^ 2) from rfl,
    projection (hn.arm d) (hn.arm d) mult_cont mult_affine hg]
  have he : (scalar d ρ).toMeasure = (independent P P).map (Function.uncurry report) := rfl
  rw [he,integral_map report_meas.aemeasurable
    (show Measurable (fun x : UnitInterval => (1-x.val)⁻¹) by fun_prop).aestronglyMeasurable]
  unfold independent
  rw [← integral_prod_swap (fun p : Input => applyVal mult p * reciprocal p.2 ^ 2)]
  have hi : Integrable (fun p : Input => 1+(p.1.val⁻¹-1)*p.2.val) (P.toMeasure.prod P.toMeasure) :=
    (integrable_const 1).add ((hs.2.sub (integrable_const 1)).mul_prod
      (compact_int continuous_subtypeVal))
  have hpos : ∀ᵐ p : Input ∂P.toMeasure.prod P.toMeasure, 0 < p.1.val :=
    Measure.quasiMeasurePreserving_fst.ae hs.1
  have eq : (fun p : Input => (1-(Function.uncurry report p).val)⁻¹) =ᵐ[P.toMeasure.prod P.toMeasure]
      (fun p => 1+(p.1.val⁻¹-1)*p.2.val) := by
    filter_upwards [hpos] with p hp
    change (1-update p.1.val p.2.val)⁻¹ = _
    have hw : 0 < W p.1.val p.2.val := by
      rw [balance]; exact add_pos_of_pos_of_nonneg hp (fires p.1 p.2).property.1
    have hu : 1 - update p.1.val p.2.val = p.1.val / W p.1.val p.2.val := by
      unfold update
      field_simp
      rw [balance]; ring
    rw [hu,inv_div]
    field_simp
    unfold W
    ring
  rw [integral_congr_ae eq]
  apply integral_mono_of_nonneg _ hi
  · filter_upwards [hpos] with p hp
    change p.2.val * p.1.val * (p.1.val⁻¹)^2 ≤ 1+(p.1.val⁻¹-1)*p.2.val
    have hh : p.2.val * p.1.val * (p.1.val⁻¹)^2 = p.2.val * p.1.val⁻¹ := by field_simp
    rw [hh]
    linarith only [p.2.property.2]
  filter_upwards with p
  exact mul_nonneg (mult p.2 p.1).property.1 (sq_nonneg _)
end Response.SAT.Frame

#print axioms Response.SAT.Frame.sq_price
