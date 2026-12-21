module

public import SATEnergyActualMarkEverySlot
public import SATEnergyActualAskUnion
@[expose] public section

/-!
# The real false request in every actual clock round

This is the first use of the .97 coefficient on the actual clock law:
the union over the literal opposite Poisson list is charged by the
same-list deleted background, so the proof does not compare averages
on unrelated histories or assume any independence across rounds.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Finset Response.ER
namespace Response.SATModel.EnergyBridge

theorem actualRootAsk_false_union_real (δ : UnitInterval) (p : WholeHalf) (i : Fin 3) (t : ℕ)
    (hOwn : ∀ᵐ r ∂halfFullKernel p,bareFromHistory r=p) :
    rawRootAsk δ i t false p ≤
      (δ.val/2)*rawRootSoft δ i p +
      ∑ j : Fin (actualArm p true).1,((physicalRoundInput δ) p (markedRelayEvent i j.val t)).toReal := by
  let a := halfFullKernel p (halfSoftEvent i)
  let z := ENNReal.ofReal (δ.val/2)
  let f := fun j : Fin (actualArm p true).1 => (physicalRoundInput δ) p (markedRelayEvent i j.val t)
  have hFin : ∀ j ∈ Finset.univ,f j ≠ ∞ := fun j _ => measure_ne_top _ _
  have hTop : a*z+∑ j,f j ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.sum_ne_top.mpr hFin⟩
  have h := ENNReal.toReal_mono hTop (actualRootAsk_false_union δ p i t hOwn)
  change rawRootAsk δ i t false p ≤ (a*z+∑ j,f j).toReal at h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
      (ENNReal.sum_ne_top.mpr hFin),ENNReal.toReal_mul,ENNReal.toReal_sum hFin] at h
  have hz : z.toReal = δ.val/2 := ENNReal.toReal_ofReal (div_nonneg δ.property.1 (by norm_num))
  have ha : a.toReal = rawRootSoft δ i p := by
    unfold a rawRootSoft physicalRoundInput
    rw [Kernel.prod_apply,Kernel.const_apply,Measure.prod_prod]
    simp
  rw [hz,ha,mul_comm _ (δ.val/2)] at h
  exact h

theorem actualNorthFalse_local_cover (δ : UnitInterval) (i : Fin 3) (t k : ℕ) :
    let T := actualNorthRound δ i t
    let G := actualNorthAsk δ i t false
    ∀ᵐ x ∂(piReport wholeChildPrior.toMeasure k).prod wholeStarArm.toMeasure,
      T.witness (reconstructBareOpp k x)*G (reconstructBareOpp k x) ≤
        (δ.val/2)*(T.witness (reconstructBareOpp k x)*T.C (reconstructBareOpp k x))+
        conditionalListMark (fun j z => T.twoMarks G (reconstructBareOpp j (z.2,x.2),z.1)) k x.1 := by
  let T := actualNorthRound δ i t
  let G := actualNorthAsk δ i t false
  have hV := fixedPhysicalLayer_ae' (validRoundEnv_ae δ i) k
  have hOwn := fixedPhysicalLayer_ae' halfFullKernel_owns_bare k
  have hBase (x : (Fin k → WholeClauseHalf) × CountedReport WholeClauseHalf)
      (hv : validRoundEnv δ i (reconstructBareOpp k x))
      (ho : ∀ᵐ r ∂halfFullKernel (reconstructBareOpp k x),bareFromHistory r = reconstructBareOpp k x) :
      T.witness (reconstructBareOpp k x)*G (reconstructBareOpp k x) ≤
        (δ.val/2)*(T.witness (reconstructBareOpp k x)*T.C (reconstructBareOpp k x))+
        ∑ j : Fin k, T.witness (reconstructBareOpp k x) *
          ((physicalRoundInput δ) (reconstructBareOpp k x) (markedRelayEvent i j.val t)).toReal := by
    let p := reconstructBareOpp k x
    have hv' := actualNorthRound_valid δ i t p hv
    have hGC : rawRootSoft δ i p = T.C p := by
      change rawRootSoft δ i p = fieldC (T.A p) (T.D p)
      rw [hv'.1,hv'.2.1]
      exact hv.2
    have hG : G p = rawRootAsk δ i t false p := hv'.2.2.2.2.2
    have hR := actualRootAsk_false_union_real δ p i t ho
    change rawRootAsk δ i t false p ≤ (δ.val/2)*rawRootSoft δ i p+
      ∑ j : Fin k,((physicalRoundInput δ) p (markedRelayEvent i j.val t)).toReal at hR
    have hw : 0 ≤ T.witness p := (by norm_num : (0:ℝ) ≤ 1).trans
      (northWitnessEval_range (T.U_range p)).1
    have ht := mul_le_mul_of_nonneg_left hR hw
    rw [← hG,hGC,mul_add,Finset.mul_sum] at ht
    rw [mul_left_comm (T.witness p) (δ.val/2)] at ht
    exact ht
  cases k with
  | zero =>
    filter_upwards [hV,hOwn] with x hx hr
    simpa only [conditionalListMark,Finset.univ_eq_empty,Finset.sum_empty] using hBase x hx hr
  | succ n =>
    filter_upwards [hV,hOwn,actualMarkedLayer_weight δ i t n] with x hx hr hw
    have h := hBase x hx hr
    exact h.trans (add_le_add le_rfl (Finset.sum_le_sum (fun j _ => hw j)))

theorem actualNorthFalse_measured (δ : UnitInterval) (i : Fin 3) (t : ℕ) :
    (∫ p,rawRootAsk δ i t false p ∂wholeBareLaw) ≤ δ.val/(2*(1-(97/100:ℝ))) := by
  let T := actualNorthRound δ i t
  let G := actualNorthAsk δ i t false
  have hEq : G =ᵐ[wholeBareLaw] rawRootAsk δ i t false := by
    filter_upwards [validRoundEnv_ae δ i] with p hp
    exact (actualNorthRound_valid δ i t p hp).2.2.2.2.2
  rw [← integral_congr_ae hEq]
  exact T.physicalBare_AV_request_from_local_cover_ae G (actualNorthAsk_measurable δ i t false)
    (actualNorthAsk_range δ i t false) δ.property.1 (actualNorthRound_calibrated δ i t)
    (actualNorthFalse_local_cover δ i t)

#print axioms actualRootAsk_false_union_real
#print axioms actualNorthFalse_local_cover
#print axioms actualNorthFalse_measured
end Response.SATModel.EnergyBridge
