module

public import SATMidBridge
public import SATTaggedOuter
@[expose] public section

/-! Integrating any certified (piecewise) affine correction at the actual
prior. Slopes may diverge as fast as inverse prior mass at the origin. -/
noncomputable section
namespace Response.SATSign.Tagged
open Response.SAT
open Response.SATModel.Boundary (regular)
open Response.ER (UnitInterval)
open MeasureTheory Real Set
local notation "Prior" => Response.SATModel.Boundary.prior

theorem cancel {Γ : ChannelLaw} (hc : Calibrated Prior Γ) (g : UnitInterval → ℝ)
    (hg : Measurable g) {D : ℝ} (hD : ∀ v, |g v| ≤ invValue v + D) :
    let C := MidCut.law Γ
    Integrable (fun u : Input => (u.2.val-u.1.val)*g u.1) C ∧
      (∫ u : Input, (u.2.val-u.1.val)*g u.1 ∂C) = 0 := by
  let C := MidCut.law Γ
  let R := (pushScalar avoid_cont Prior Prior).toMeasure
  have hpair := hc.push hc avoid_cont avoid_affine
  have hmap : C.map Prod.fst = R := hpair.fst
  have hn : Integrable g R := by
    refine ((pairInv_push regular).1.add (integrable_const D)).mono'
      hg.aestronglyMeasurable (.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    exact hD v
  have hi : Integrable (fun u : Input => g u.1) C := by
    apply (integrable_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rwa [hmap]
  have hx : Integrable (fun u : Input => u.1.val * g u.1) C :=
    hi.bdd_mul (measurable_subtypeVal.comp measurable_fst).aestronglyMeasurable
      (c := 1) (.of_forall fun u => by
        rw [Real.norm_eq_abs,abs_of_nonneg u.1.property.1]; exact u.1.property.2)
  have hy : Integrable (fun u : Input => u.2.val * g u.1) C :=
    hi.bdd_mul (measurable_subtypeVal.comp measurable_snd).aestronglyMeasurable
      (c := 1) (.of_forall fun u => by
        rw [Real.norm_eq_abs,abs_of_nonneg u.2.property.1]; exact u.2.property.2)
  have he : (∫ u : Input, u.1.val * g u.1 ∂C) =
      ∫ v : UnitInterval, v.val * g v ∂R := by
    rw [← hmap,integral_map measurable_fst.aemeasurable
      (show Measurable (fun v : UnitInterval => v.val * g v) from
        measurable_subtypeVal.mul hg).aestronglyMeasurable]
  simp only [sub_mul]
  refine ⟨hy.sub hx, ?_⟩
  rw [integral_sub hy hx,he,sub_eq_zero]
  exact highCalibrated_weighted_projection hpair hg

theorem dust_charge {Γ : ChannelLaw} (hc : Calibrated Prior Γ)
    {A : Input → ℝ} (hA : Continuous A) {g : UnitInterval → ℝ}
    (hg : Measurable g) {D : ℝ} (hD : ∀ v, |g v| ≤ invValue v + D)
    (h : ∀ u : Input, 0 < u.1.val →
      Frame.dust u ≤ A u+(u.2.val-u.1.val)*g u.1) :
    (∫ u : Input, Frame.dust u ∂MidCut.law Γ) ≤ ∫ u, A u ∂MidCut.law Γ := by
  have hpos : ∀ᵐ u : Input ∂MidCut.law Γ, 0 < u.1.val := by
    have hmap := (hc.push hc avoid_cont avoid_affine).fst
    have ht : ∀ᵐ x : UnitInterval ∂(MidCut.law Γ).map Prod.fst, 0 < x.val := by
      rw [MidCut.law,hmap]
      exact positive_avoid regular
    exact ae_of_ae_map measurable_fst.aemeasurable ht
  have hl : ∀ᵐ u : Input ∂MidCut.law Γ, Frame.dust u ≤ A u+(u.2.val-u.1.val)*g u.1 :=
    hpos.mono h
  have hm := cancel hc g hg hD
  have hi : Integrable A (MidCut.law Γ) := compact_int hA
  have hh : Integrable (fun u : Input => A u+(u.2.val-u.1.val)*g u.1)
      (MidCut.law Γ) := hi.add hm.1
  have hd : Integrable Frame.dust (MidCut.law Γ) :=
    hh.mono' Frame.dust_meas.aestronglyMeasurable (by
      filter_upwards [hl] with u hu
      rw [Real.norm_of_nonneg (Frame.dust_nn u)]
      exact hu)
  have hx := integral_mono_ae hd hh hl
  rw [integral_add hi hm.1,hm.2,add_zero] at hx
  exact hx

#print axioms dust_charge
end Response.SATSign.Tagged
