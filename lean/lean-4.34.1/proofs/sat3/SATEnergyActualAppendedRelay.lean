module

public import SATEnergyRawMarkedRelayBound
public import SATEnergyActualBootFalse
@[expose] public section

/-!
# One actual marked clause pays its true normalized relay charge

The original physical denominator, the same off-path vacancy, and both
false-available sibling states are kept. Ordinary selection does not
make them independent; it divides the pre-selection product bound by
the original physical retained mass.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

theorem actualAppendedRelay_measure
    (p : WholeStar) (e : WholeClauseHalf) (δ : UnitInterval) (i : Fin 3) (t : ℕ)
    (hChild : ∀ b : Bool,∀ᵐ r ∂halfFullKernel (if b then e.2 else e.1),∀ d,
      (r d).1 = if b then e.2 else e.1)
    (hFull : ∀ S : Set MarkAndLabels,MeasurableSet S →
      (halfFullKernel (gatherStar (appendOpposite p e))).prod (isolatedLabelLaw δ) S =
        ((rawChildHistories (gatherStar (appendOpposite p e))).prod (isolatedLabelLaw δ))
          ((withStarLabels (Z:=HalfClockLabels) (gatherStar (appendOpposite p e)) ⁻¹' S) ∩
            (keptChildHistories (gatherStar (appendOpposite p e)) ×ˢ (Set.univ : Set HalfClockLabels))) /
          ENNReal.ofReal (windowNormalizer (gatherStar (appendOpposite p e))))
    (hOff : ((rawChildHistories (gatherStar p)).prod (isolatedLabelLaw δ)) (rawOffVacancy (gatherStar p) i t) =
      (physicalRoundInput δ) (gatherStar p) (actualVacancyEvent i t)*
        ENNReal.ofReal (windowNormalizer (gatherStar p))) :
    ((physicalRoundInput δ) (gatherStar (appendOpposite p e))) (markedRelayEvent i p.1.1 t) ≤
      (physicalRoundInput δ) (gatherStar p) (actualVacancyEvent i t)*
        ENNReal.ofReal (windowNormalizer (gatherStar p)) *
      (((physicalRoundInput δ) e.1) (actualAskEvent i t false) *
          ((physicalRoundInput δ) e.2) (actualBootFalseEvent i t) +
        ((physicalRoundInput δ) e.1) (actualBootFalseEvent i t) *
          ((physicalRoundInput δ) e.2) (actualAskEvent i t false)) /
        ENNReal.ofReal (windowNormalizer (gatherStar (appendOpposite p e))) := by
  rw [show (physicalRoundInput δ) (gatherStar (appendOpposite p e)) =
    (halfFullKernel (gatherStar (appendOpposite p e))).prod (isolatedLabelLaw δ) by
    rw [physicalRoundInput,Kernel.prod_apply,Kernel.const_apply],
    hFull _ (markedRelayEvent_measurable _ _ _)]
  apply ENNReal.div_le_div_right
  have he := rawMarkedRelayInput_cover p e δ i t hChild
  dsimp only at he
  rw [hOff] at he
  exact (measure_mono Set.inter_subset_left).trans he

theorem actualAppendedRelay_real
    (p : WholeStar) (e : WholeClauseHalf) (δ : UnitInterval) (i : Fin 3) (t : ℕ)
    (hChild : ∀ b : Bool,∀ᵐ r ∂halfFullKernel (if b then e.2 else e.1),∀ d,
      (r d).1 = if b then e.2 else e.1)
    (hFull : ∀ S : Set MarkAndLabels,MeasurableSet S →
      (halfFullKernel (gatherStar (appendOpposite p e))).prod (isolatedLabelLaw δ) S =
        ((rawChildHistories (gatherStar (appendOpposite p e))).prod (isolatedLabelLaw δ))
          ((withStarLabels (Z:=HalfClockLabels) (gatherStar (appendOpposite p e)) ⁻¹' S) ∩
            (keptChildHistories (gatherStar (appendOpposite p e)) ×ˢ (Set.univ : Set HalfClockLabels))) /
          ENNReal.ofReal (windowNormalizer (gatherStar (appendOpposite p e))))
    (hOff : ((rawChildHistories (gatherStar p)).prod (isolatedLabelLaw δ)) (rawOffVacancy (gatherStar p) i t) =
      (physicalRoundInput δ) (gatherStar p) (actualVacancyEvent i t)*
        ENNReal.ofReal (windowNormalizer (gatherStar p)))
    (hp : goodBare (gatherStar p)) (hf : goodBare (gatherStar (appendOpposite p e)))
    (hLeft : ((physicalRoundInput δ) e.1 (actualBootFalseEvent i t)).toReal =
      (e.1 0).val + rawRootOldFalse δ i t e.1)
    (hRight : ((physicalRoundInput δ) e.2 (actualBootFalseEvent i t)).toReal =
      (e.2 0).val + rawRootOldFalse δ i t e.2) :
    ((physicalRoundInput δ) (gatherStar (appendOpposite p e)) (markedRelayEvent i p.1.1 t)).toReal ≤
      rawRootVacancy δ i t (gatherStar p) *
      (rawRootAsk δ i t false e.1*((e.2 0).val+rawRootOldFalse δ i t e.2) +
        rawRootAsk δ i t false e.2*((e.1 0).val+rawRootOldFalse δ i t e.1)) /
      (1-(e.1 0).val*(e.2 0).val*fieldV (trueRoundA (gatherStar p)) (trueRoundD (gatherStar p))) := by
  let f := gatherStar (appendOpposite p e)
  let q := gatherStar p
  have hwf := visibleOneNormalizer_pos f hf
  have hwp := visibleOneNormalizer_pos q hp
  have hN : ENNReal.ofReal (windowNormalizer f) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hwf)
  have he := actualAppendedRelay_measure p e δ i t hChild hFull hOff
  have hfin : (physicalRoundInput δ) q (actualVacancyEvent i t) *
        ENNReal.ofReal (windowNormalizer q) *
      (((physicalRoundInput δ) e.1) (actualAskEvent i t false) *
          ((physicalRoundInput δ) e.2) (actualBootFalseEvent i t) +
        ((physicalRoundInput δ) e.1) (actualBootFalseEvent i t) *
          ((physicalRoundInput δ) e.2) (actualAskEvent i t false)) /
        ENNReal.ofReal (windowNormalizer f) ≠ ⊤ := by
    exact ENNReal.div_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _),
          ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)⟩)) hN
  have hr := ENNReal.toReal_mono hfin he
  rw [ENNReal.toReal_div] at hr
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hwp.le,
    ENNReal.toReal_ofReal hwf.le,
    ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,hLeft,hRight] at hr
  change _ ≤ (rawRootVacancy δ i t q * windowNormalizer q) *
    (rawRootAsk δ i t false e.1*((e.2 0).val + rawRootOldFalse δ i t e.2) +
      ((e.1 0).val + rawRootOldFalse δ i t e.1)*rawRootAsk δ i t false e.2) /
      windowNormalizer f at hr
  rw [show windowNormalizer f = windowNormalizer q *
       (1-(e.1 0).val*(e.2 0).val*fieldV (trueRoundA q) (trueRoundD q))
    from appendOpposite_normalizer p e hp] at hr
  rw [mul_comm ((e.1 0).val + rawRootOldFalse δ i t e.1) (rawRootAsk δ i t false e.2),
      mul_comm (rawRootVacancy δ i t q) (windowNormalizer q),
      mul_assoc,mul_div_mul_left _ _ hwp.ne'] at hr
  exact hr

#print axioms actualAppendedRelay_measure
#print axioms actualAppendedRelay_real
end Response.SATModel.EnergyBridge
