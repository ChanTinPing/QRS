module

public import SATReverseMarkedTravel
public import SATEnergyActualRelayWeight
@[expose] public section

/-! One genuine appended clause pays exactly its original denominator.
No clock eligibility and no conditional independent children are used. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory ProbabilityTheory Filter Response.ER
open Response.SATModel.EnergyBridge Response.SATSign.Schur
namespace Response.SATModel.ReverseReport

def unassignedTime : UnitInterval := ⟨0,by norm_num,by norm_num⟩

def bareValid := validRoundEnv unassignedTime (0 : Fin 3)

theorem bareValid_ae : ∀ᵐ p ∂wholeBareLaw,bareValid p := validRoundEnv_ae _ _

theorem bareRound_actual (p : WholeHalf) (hp : bareValid p) :
    bareRound.A p = trueRoundA p ∧ bareRound.D p = trueRoundD p ∧
      bareRound.U p = (p 0).val := by
  have h := actualNorthRound_valid unassignedTime 0 0 p hp
  exact ⟨h.1,h.2.1,h.2.2.2.2.1⟩

theorem markedTravel_append_weight (p : WholeStar) (e : WholeClauseHalf) (n : ℕ)
    (hoff : bareValid (gatherStar p))
    (hfull : bareValid (gatherStar (appendOpposite p e)))
    (hx : bareValid e.1) (hz : bareValid e.2)
    (owner : ∀ b : Bool, ∀ᵐ r ∂halfFullKernel (if b then e.2 else e.1),∀ d,
      (r d).1 = if b then e.2 else e.1)
    (selFull : assembledUnnormalized (gatherStar (appendOpposite p e)) =
      ENNReal.ofReal (windowNormalizer (gatherStar (appendOpposite p e))) •
        halfFullKernel (gatherStar (appendOpposite p e)))
    (back : rawChildHistories (gatherStar p) (rawSoft (gatherStar p)) =
      ENNReal.ofReal (windowNormalizer (gatherStar p)) * ENNReal.ofReal (bareRound.C (gatherStar p)))
    (xt : genuineTravel n e.1 = (halfFullKernel e.1 (travelSet n)).toReal)
    (zt : genuineTravel n e.2 = (halfFullKernel e.2 (travelSet n)).toReal)
    (xb : halfFullKernel e.1 sendsOne = ENNReal.ofReal (e.1 0).val)
    (zb : halfFullKernel e.2 sendsOne = ENNReal.ofReal (e.2 0).val) :
    let f := gatherStar (appendOpposite p e)
    bareRound.witness f * (halfFullKernel f (markedTravel n p.1.1)).toReal ≤
      bareRound.twoMarks (genuineTravel n) (gatherStar p,e) := by
  let T := bareRound
  let G := genuineTravel n
  let q := gatherStar p
  let f := gatherStar (appendOpposite p e)
  have hwf := visibleOneNormalizer_pos f hfull.1
  have hwq := visibleOneNormalizer_pos q hoff.1
  have ho := bareRound_actual q hoff
  have hf := bareRound_actual f hfull
  have hX := bareRound_actual e.1 hx
  have hZ := bareRound_actual e.2 hz
  have hA : T.A f = T.A q*(1-T.U e.1*T.U e.2) := by
    rw [hf.1,ho.1,hX.2.2,hZ.2.2]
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
  have hr := markedTravel_raw_charge p e n owner
  dsimp only at hr
  have hs : assembledHalf f ⁻¹' markedTravel n p.1.1 ⊆ keptChildHistories f :=
    fun r h => rawSoft_kept f h.1
  rw [← inter_eq_left.mpr hs,selected_event_weight f (markedTravel_measurable _ _) selFull,back,xb,zb] at hr
  have htop : (ENNReal.ofReal (windowNormalizer q) * ENNReal.ofReal (T.C q)) *
      (halfFullKernel e.1 (travelSet n) * ENNReal.ofReal (e.2 0).val +
       ENNReal.ofReal (e.1 0).val * halfFullKernel e.2 (travelSet n)) ≠ ∞ := by finiteness
  have hprod : (halfFullKernel e.1 (travelSet n) * ENNReal.ofReal (e.2 0).val) ≠ ∞ := by finiteness
  have hprod' : (ENNReal.ofReal (e.1 0).val * halfFullKernel e.2 (travelSet n)) ≠ ∞ := by finiteness
  have ht := ENNReal.toReal_mono htop hr
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hwf.le,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hwq.le,ENNReal.toReal_ofReal (T.C_range q).1,ENNReal.toReal_add hprod hprod',
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (e.1 0).property.1,
    ENNReal.toReal_ofReal (e.2 0).property.1,← xt,← zt,← hX.2.2,← hZ.2.2] at ht
  have hN : windowNormalizer f = windowNormalizer q*(1-T.U e.1*T.U e.2*T.V q) := by
    rw [hX.2.2,hZ.2.2,hV]
    exact appendOpposite_normalizer p e hoff.1
  rw [hN] at ht
  have hL : windowNormalizer q*((1-T.U e.1*T.U e.2*T.V q) *
       (halfFullKernel f (markedTravel n p.1.1)).toReal) ≤
       windowNormalizer q*(T.C q*(G e.1*T.U e.2+T.U e.1*G e.2)) := by
    convert ht using 1 <;> ring
  have hp := le_of_mul_le_mul_left hL hwq
  have hpos := T.insertionNormalizer_pos q (T.U_range e.1) (T.U_range e.2)
  have hreal : (halfFullKernel f (markedTravel n p.1.1)).toReal ≤
    T.C q * (G e.1*T.U e.2+T.U e.1*G e.2)/(1-T.U e.1*T.U e.2*T.V q) :=
    (le_div_iff₀ hpos).mpr ((mul_comm _ _).trans_le hp)
  have hw : 0 ≤ T.witness f := (by norm_num : (0:ℝ) ≤ 1).trans (northWitnessEval_range (T.U_range f)).1
  refine (mul_le_mul_of_nonneg_left hreal hw).trans_eq ?_
  simp only [NorthRoundState.twoMarks,NorthRoundState.markWeight,NorthRoundState.pointwiseResponse,
    NorthRoundState.witness,Prod.swap]
  rw [hU]
  change _ = G e.1*(T.soft q * (T.U e.2 + T.oldFalse e.2) / _ * _) +
    G e.2*(T.soft q * (T.U e.1 + T.oldFalse e.1) / _ * _)
  rw [show T.soft q = T.C q from rfl,show T.oldFalse e.1 = 0 from rfl,
    show T.oldFalse e.2 = 0 from rfl]
  rw [add_zero,add_zero,mul_comm (T.U e.2) (T.U e.1)]
  ring

#print axioms markedTravel_append_weight
end Response.SATModel.ReverseReport
