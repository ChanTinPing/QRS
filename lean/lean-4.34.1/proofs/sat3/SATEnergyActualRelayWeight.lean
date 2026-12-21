module

public import SATEnergyActualAppendedRelay
public import SATEnergyActualNorthState
public import SATEnergyActualPoissonAE
public import SATEnergyMeasuredMarkedRelay
@[expose] public section

/-!
# Direct substitution of actual clock probabilities into the analytic relay weight

No choice of a probability probe or a matching abstract witness remains
at this port. The physical denominator and the parent field are those
of the same inserted child pair. This theorem lets the Poisson cover
call the existing analytic bound without re-proving its coefficients.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

theorem actualNorthRound_valid (δ : UnitInterval) (i : Fin 3) (t : ℕ) (p : WholeHalf)
    (h : validRoundEnv δ i p) :
    let T := actualNorthRound δ i t
    T.A p = trueRoundA p ∧ T.D p = trueRoundD p ∧ T.soft p = rawRootVacancy δ i t p ∧
      T.oldFalse p = rawRootOldFalse δ i t p ∧ T.U p = (p 0).val ∧
      actualNorthAsk δ i t false p = rawRootAsk δ i t false p := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (if validRoundEnv δ i p then _ else _) = _
    rw [ite_eq_left h]
  · change (if validRoundEnv δ i p then _ else _) = _
    rw [ite_eq_left h]
  · change (if validRoundEnv δ i p then _ else _) = _
    rw [ite_eq_left h]
  · change (if validRoundEnv δ i p then _ else _) = _
    rw [ite_eq_left h]
  · change fieldU (if validRoundEnv δ i p then trueRoundA p else 1)
      (if validRoundEnv δ i p then trueRoundD p else 1) = _
    rw [ite_eq_left h,ite_eq_left h]
    exact (congrArg Subtype.val (h.1.1 0)).symm
  · exact ite_eq_left h

theorem actualAppendedRelay_weight (p : WholeStar) (e : WholeClauseHalf)
    (δ : UnitInterval) (i : Fin 3) (t : ℕ)
    (hoff : validRoundEnv δ i (gatherStar p))
    (hfull : validRoundEnv δ i (gatherStar (appendOpposite p e)))
    (hx : validRoundEnv δ i e.1) (hz : validRoundEnv δ i e.2)
    (realMark :
      ((physicalRoundInput δ) (gatherStar (appendOpposite p e)) (markedRelayEvent i p.1.1 t)).toReal ≤
        rawRootVacancy δ i t (gatherStar p) *
        (rawRootAsk δ i t false e.1*((e.2 0).val+rawRootOldFalse δ i t e.2) +
          rawRootAsk δ i t false e.2*((e.1 0).val+rawRootOldFalse δ i t e.1)) /
        (1-(e.1 0).val*(e.2 0).val*fieldV (trueRoundA (gatherStar p)) (trueRoundD (gatherStar p)))) :
    let T := actualNorthRound δ i t
    let G := actualNorthAsk δ i t false
    T.witness (gatherStar (appendOpposite p e)) *
      ((physicalRoundInput δ) (gatherStar (appendOpposite p e)) (markedRelayEvent i p.1.1 t)).toReal ≤
        T.twoMarks G (gatherStar p,e) := by
  let T := actualNorthRound δ i t
  let G := actualNorthAsk δ i t false
  let q := gatherStar p
  let f := gatherStar (appendOpposite p e)
  have ho := actualNorthRound_valid δ i t q hoff
  have hf := actualNorthRound_valid δ i t f hfull
  have hX := actualNorthRound_valid δ i t e.1 hx
  have hZ := actualNorthRound_valid δ i t e.2 hz
  change T.A q = _ ∧ T.D q = _ ∧ T.soft q = _ ∧ T.oldFalse q = _ ∧ T.U q = _ ∧ G q = _ at ho
  change T.A f = _ ∧ T.D f = _ ∧ T.soft f = _ ∧ T.oldFalse f = _ ∧ T.U f = _ ∧ G f = _ at hf
  change T.A e.1 = _ ∧ T.D e.1 = _ ∧ T.soft e.1 = _ ∧ T.oldFalse e.1 = _ ∧ T.U e.1 = _ ∧ G e.1 = _ at hX
  change T.A e.2 = _ ∧ T.D e.2 = _ ∧ T.soft e.2 = _ ∧ T.oldFalse e.2 = _ ∧ T.U e.2 = _ ∧ G e.2 = _ at hZ
  have hA : T.A f = T.A q*(1-T.U e.1*T.U e.2) := by
    rw [hf.1,ho.1,hX.2.2.2.2.1,hZ.2.2.2.2.1]
    exact appendOpposite_trueA p e
  have hD : T.D f=T.D q := by
    rw [hf.2.1,ho.2.1]
    rfl
  have hV : T.V q = fieldV (trueRoundA q) (trueRoundD q) := by
    unfold NorthRoundState.V
    rw [ho.1,ho.2.1]
  have hU : T.U f = (T.U q+T.U e.1*T.U e.2*T.C q)/(1-T.U e.1*T.U e.2*T.V q) := by
    rw [← T.insertionField_U q (T.U_range e.1) (T.U_range e.2)]
    change fieldU (T.A f) (T.D f) = fieldU (T.A q*(1-T.U e.1*T.U e.2)) (T.D q)
    rw [hA,hD]
  change _ ≤ rawRootVacancy δ i t q * _ / _ at realMark
  rw [← ho.2.2.1,← hX.2.2.2.2.2,← hZ.2.2.2.2.2,
    ← hX.2.2.2.2.1,← hZ.2.2.2.2.1,← hX.2.2.2.1,← hZ.2.2.2.1,← hV] at realMark
  have hp : 0 ≤ T.witness f := (le_trans (by norm_num) (northWitnessEval_range (T.U_range f)).1)
  refine (mul_le_mul_of_nonneg_left realMark hp).trans_eq ?_
  simp only [NorthRoundState.twoMarks,NorthRoundState.markWeight,NorthRoundState.pointwiseResponse,
    NorthRoundState.witness,Prod.swap]
  rw [hU]
  rw [mul_comm (T.U e.2) (T.U e.1)]
  ring

#print axioms actualAppendedRelay_weight
end Response.SATModel.EnergyBridge
