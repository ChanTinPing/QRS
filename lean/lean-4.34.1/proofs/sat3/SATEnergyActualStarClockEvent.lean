module

public import SATEnergyActualSelectedStar
public import SATEnergyActualMeasuredClock
@[expose] public section

/-!
# The same complete root clock under the raw child law and the physical law

All additional site randomness is independent of the old hard selection.
The identity is for an arbitrary measurable event of the entire
assembled half and these very same labels. In particular it does not
claim freshly independent relays after recording a clock history.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

theorem actualFullHalf_normalized :
    ∀ᵐ p ∂wholeBareLaw, halfFullKernel p =
      (ENNReal.ofReal (windowNormalizer p))⁻¹ • assembledUnnormalized p := by
  filter_upwards [actualFullHalf_selectedChildren,goodBare_ae] with p hp hg
  rw [hp,smul_smul,ENNReal.inv_mul_cancel
    (ne_of_gt (ENNReal.ofReal_pos.mpr (visibleOneNormalizer_pos p hg))) ENNReal.ofReal_ne_top,one_smul]

section ExtraLabels
variable {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [SigmaFinite ν]

def withStarLabels (p : WholeHalf) (x : ChildHistoryFamily p × Z) : MarkedPath × Z :=
  (assembledHalf p x.1,x.2)

theorem withStarLabels_measurable (p : WholeHalf) : Measurable (withStarLabels (Z:=Z) p) :=
  ((assembledHalf_measurable p).comp measurable_fst).prodMk measurable_snd

theorem actualFullHalf_with_same_labels :
    ∀ᵐ p ∂wholeBareLaw,(halfFullKernel p).prod ν =
      (ENNReal.ofReal (windowNormalizer p))⁻¹ •
        Measure.map (withStarLabels (Z:=Z) p)
          (((rawChildHistories p).restrict (keptChildHistories p)).prod ν) := by
  filter_upwards [actualFullHalf_normalized] with p hp
  rw [hp,Measure.prod_smul_left,assembledUnnormalized]
  unfold withStarLabels
  have hm : (fun x : ChildHistoryFamily p × Z => (assembledHalf p x.1,x.2)) =
      Prod.map (assembledHalf p) id := rfl
  rw [hm,← Measure.map_prod_map _ _ (assembledHalf_measurable p) measurable_id,Measure.map_id]

theorem actualFullHalf_event_same_labels :
    ∀ᵐ p ∂wholeBareLaw,∀ S : Set (MarkedPath × Z),MeasurableSet S →
      (halfFullKernel p).prod ν S =
        ((rawChildHistories p).prod ν)
          ((withStarLabels (Z:=Z) p ⁻¹' S) ∩ (keptChildHistories p ×ˢ (Set.univ : Set Z))) /
          ENNReal.ofReal (windowNormalizer p) := by
  filter_upwards [actualFullHalf_with_same_labels ν] with p hp
  intro S hS
  have hprod : ((rawChildHistories p).restrict (keptChildHistories p)).prod ν =
      ((rawChildHistories p).prod ν).restrict (keptChildHistories p ×ˢ (Set.univ : Set Z)) := by
    simpa using Measure.prod_restrict (μ := rawChildHistories p) (ν := ν)
      (keptChildHistories p) (Set.univ : Set Z)
  rw [hp,_root_.smul_apply,Measure.map_apply (withStarLabels_measurable p) hS,hprod,Measure.restrict_apply
      (hS.preimage (withStarLabels_measurable p)),smul_eq_mul,div_eq_mul_inv,mul_comm]

end ExtraLabels

#print axioms actualFullHalf_normalized
#print axioms actualFullHalf_event_same_labels
end Response.SATModel.EnergyBridge
