module

public import SATReverseVariableSignalCost
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}


abbrev PairHalf := WholeHalf × WholeHalf

def pairY (p : PairHalf) := bareRound.U p.1 * bareRound.U p.2

theorem pairY_mem (p : PairHalf) : pairY p ∈ Ico 0 1 :=
  product_field (bareRound.U_range _) (bareRound.U_range _)

def ValidMarkedHalf (x : WholeHalf) :=
  bareValid x ∧ halfFullKernel x (rootWarning ⁻¹' {true}) = ENNReal.ofReal (x 0).val

theorem validMarkedPair : ∀ᵐ p : PairHalf ∂wholeBareLaw.prod wholeBareLaw,
    ValidMarkedHalf p.1 ∧ ValidMarkedHalf p.2 := by
  have ha : ∀ᵐ x ∂wholeBareLaw, ValidMarkedHalf x := bareValid_ae.and halfFullKernel_root_mass
  exact (Measure.quasiMeasurePreserving_fst.ae ha).and (Measure.quasiMeasurePreserving_snd.ae ha)

theorem cRaw (p : PairHalf) (r : MarkedPath × MarkedPath)
    (ha : ValidMarkedHalf p.1) (hb : ValidMarkedHalf p.2) :
    clauseFieldLive (p,r) = pairY p := by
  have hx : clauseFieldVal (p,r) = pairY p := by
    rw [pairY,(bareRound_actual p.1 ha.1).2.2,(bareRound_actual p.2 hb.1).2.2]
    rfl
  have hi : clauseFieldVal (p,r) ∈ Ico 0 1 := hx.symm ▸ pairY_mem p
  rw [clauseFieldLive,interiorized_eq hi]
  exact hx

def pairKernel (p : PairHalf) := (halfFullKernel p.1).prod (halfFullKernel p.2)

theorem pair_bit (p : PairHalf) (ha : ValidMarkedHalf p.1) (hb : ValidMarkedHalf p.2)
    (i j : Bool) :
    pairKernel p (variableBitEvent i ×ˢ variableBitEvent j) =
      ENNReal.ofReal (bitMass (bareRound.U p.1) i * bitMass (bareRound.U p.2) j) := by
  rw [pairKernel,Measure.prod_prod,rawHalf_given_bit p.1 ha.2 i,rawHalf_given_bit p.2 hb.2 j,
    (bareRound_actual p.1 ha.1).2.2,(bareRound_actual p.2 hb.1).2.2,
    ENNReal.ofReal_mul (bitMass_mem (p.1 0).property i).1]

theorem cMiss (K : HalfReader d) (p : PairHalf)
    (ha : ValidMarkedHalf p.1) (hb : ValidMarkedHalf p.2) :
    (∫⁻ r,forwardC K (literalClauseLabel d (p,r)) ∂pairKernel p) =
      ENNReal.ofReal (1-pairY p) * ENNReal.ofReal (realClauseGap K p) := by
  have hb' : Measurable (fun r : MarkedPath × MarkedPath => rootWarning r.1 && rootWarning r.2) :=
    (measurable_of_countable (fun q : Bool × Bool=>q.1 && q.2)).comp
      ((rootWarning_measurable.comp measurable_fst).prodMk (rootWarning_measurable.comp measurable_snd))
  refine (miss_integral _ hb' (ENNReal.ofReal (realClauseGap K p))).trans ?_
  have he : clauseBitEvent false = (variableBitEvent true ×ˢ variableBitEvent true)ᶜ := by
    ext r
    simp [clauseBitEvent,variableBitEvent]
  change pairKernel p (clauseBitEvent false) * _ = _
  let _ : IsProbabilityMeasure (pairKernel p) := by unfold pairKernel; infer_instance
  rw [he,measure_compl ((variableBitEvent_measurable _).prod (variableBitEvent_measurable _))
    (measure_ne_top _ _),measure_univ,pair_bit p ha hb,← ENNReal.ofReal_one,
    ENNReal.ofReal_sub _ (pairY_mem p).1]
  rfl

theorem cPay (K : HalfReader d) (p : PairHalf)
    (ha : ValidMarkedHalf p.1) (hb : ValidMarkedHalf p.2) :
    (∫⁻ r,miss (cSignal (p,r)) (clausePay K (p,r)) ∂pairKernel p) =
      ENNReal.ofReal (1-pairY p) * ENNReal.ofReal (clauseStep bareRound (realVariableGap K) p) := by
  let a := variableBitEvent false ×ˢ variableBitEvent true
  let b := variableBitEvent true ×ˢ variableBitEvent false
  have hma : MeasurableSet a := (variableBitEvent_measurable _).prod (variableBitEvent_measurable _)
  have hmb : MeasurableSet b := (variableBitEvent_measurable _).prod (variableBitEvent_measurable _)
  have he : (fun r=>miss (cSignal (p,r)) (clausePay K (p,r))) =
      (fun r=>a.indicator (fun _=>ENNReal.ofReal (realVariableGap K p.1)) r +
        b.indicator (fun _=>ENNReal.ofReal (realVariableGap K p.2)) r) := by
    funext r
    cases hr : rootWarning r.1 <;> cases ht : rootWarning r.2 <;>
      simp [a,b,indicator,variableBitEvent,miss,cSignal,clausePay,hitPayment,clauseHalfSnapshot,
        hr,ht,realVariableGap,actualShapeReport]
  rw [he,lintegral_add_left (measurable_const.indicator hma),lintegral_indicator hma,
    lintegral_indicator hmb,setLIntegral_const,setLIntegral_const]
  unfold a b
  rw [pair_bit p ha hb,pair_bit p ha hb,mul_comm (ENNReal.ofReal (realVariableGap K p.1)),
    mul_comm (ENNReal.ofReal (realVariableGap K p.2))]
  have hx := bareRound.U_range p.1
  have hz := bareRound.U_range p.2
  have hd := sub_pos.mpr (pairY_mem p).2
  have hg : ∀ t,realVariableGap K t ∈ Icc 0 1 := fun _=>gap_range _
  change ENNReal.ofReal ((1-bareRound.U p.1)*bareRound.U p.2) * _ +
    ENNReal.ofReal (bareRound.U p.1*(1-bareRound.U p.2)) * _ = _
  have h₁ := mul_nonneg (sub_nonneg.mpr hx.2.le) hz.1
  have h₂ := mul_nonneg hx.1 (sub_nonneg.mpr hz.2.le)
  rw [← ENNReal.ofReal_mul h₁,← ENNReal.ofReal_mul h₂,
    ← ENNReal.ofReal_add (mul_nonneg h₁ (hg _).1) (mul_nonneg h₂ (hg _).1),
    ← ENNReal.ofReal_mul hd.le]
  congr 1
  unfold clauseStep turn pairY
  rw [mul_comm (bareRound.U p.2) (bareRound.U p.1)]
  unfold pairY at hd
  field_simp

#print axioms cPay
end Response.SATModel.ReverseReport
