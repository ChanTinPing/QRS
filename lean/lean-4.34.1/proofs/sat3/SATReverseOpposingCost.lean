module

public import SATReverseOmitBit
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}


def oppCost (s : Bool) : ℝ≥0∞ := if s then
    ∫⁻ p,ENNReal.ofReal (variableFieldInv p) ∂variableCavityRecordLaw else
    ∫⁻ p,ENNReal.ofReal (clauseFieldInv p) ∂clauseCavityRecordLaw

theorem oppCost_fin (s : Bool) : oppCost s ≠ ∞ := by
  cases s
  · have hi : Integrable clauseFieldInv clauseCavityRecordLaw := by
      simpa only [pow_one,clauseFieldInv,Function.comp_def] using clauseInterior_moment 1
    exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
      (.of_forall fun _=>fieldInverse_nonneg _)).mpr hi
  · have hi : Integrable variableFieldInv variableCavityRecordLaw := by
      simpa only [pow_one,variableFieldInv,Function.comp_def] using variableInterior_moment 1
    exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
      (.of_forall fun _=>fieldInverse_nonneg _)).mpr hi

theorem gapAlong_bound (K : HalfReader d) (s : Bool) :
    (∫⁻ p,opposing s p * gapAlong K s p ∂variableCavityRecordLaw.prod clauseCavityRecordLaw) ≤
      oppCost s * (if s then scaledC (fun _=>1) K else scaledV variableTest K) := by
  cases s
  · let g := fun v=>forwardV K (literalVariableLabel d v)
    let w := fun c=>ENNReal.ofReal (clauseFieldInv c)
    have hg : Measurable g :=
      (measurable_of_countable (forwardV K)).comp (literalVariableLabel_measurable d)
    have hw : Measurable w :=
      (fieldInverse_measurable.comp (interiorized_measurable clauseFieldVal_measurable)).ennreal_ofReal
    change (∫⁻ p,w p.2*g p.1 ∂variableCavityRecordLaw.prod clauseCavityRecordLaw) ≤
      (∫⁻ z,w z ∂clauseCavityRecordLaw)*scaledV variableTest K
    simp_rw [mul_comm (w _) (g _)]
    rw [lintegral_prod_mul hg.aemeasurable hw.aemeasurable,mul_comm]
    unfold scaledV
    refine mul_le_mul_right (lintegral_mono fun p=>?_) _
    have hp : 1 ≤ ENNReal.ofReal (variableTest (variableFieldLive p)) :=
      ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal
        (northWitnessEval_range (interiorized variableFieldVal p).property).1)
    exact le_mul_of_one_le_left (bot_le) hp
  · let g := fun c=>forwardC K (literalClauseLabel d c)
    let w := fun v=>ENNReal.ofReal (variableFieldInv v)
    have hg : Measurable g :=
      (measurable_of_countable (forwardC K)).comp (literalClauseLabel_measurable d)
    have hw : Measurable w :=
      (fieldInverse_measurable.comp (interiorized_measurable variableFieldVal_measurable)).ennreal_ofReal
    change (∫⁻ p,w p.1*g p.2 ∂variableCavityRecordLaw.prod clauseCavityRecordLaw) ≤
      (∫⁻ z,w z ∂variableCavityRecordLaw)*scaledC (fun _=>1) K
    rw [lintegral_prod_mul hw.aemeasurable hg.aemeasurable]
    simp [scaledC,g]

def singleCost (s : Bool) : ℝ≥0∞ :=
  2 * (1 + baseFactor * (2 * (oppCost s * ENNReal.ofReal (2*slope+1))))

theorem singleCost_fin (s : Bool) : singleCost s ≠ ∞ := by
  have ho := oppCost_fin s
  have hb := baseFactor_fin
  unfold singleCost
  finiteness

theorem real_cost (h : CountableFixed d Γ) (K : HalfReader d) {ε : ℝ} (hε : 0<ε)
    (ha : ∀ s,payAt (h.reply s) (canonical K s) ≤ ENNReal.ofReal ε)
    (hv : scaledV variableTest K ≤ ENNReal.ofReal (slope*ε))
    (hc : scaledC (fun _=>1) K ≤ ENNReal.ofReal ((2*slope+1)*ε)) (s : Bool) :
    payAt (h.reply s) (dropSign K s) ≤ singleCost s * ENNReal.ofReal ε := by
  have he : payAt (h.reply s) (dropSign K s) ≤ 2 * payAt (h.reply s) (dropBit K s) := by
    cases s
    · change payAt (h.reply false) (dropBit K false) ≤ _
      exact le_mul_of_one_le_left (bot_le) (by norm_num)
    · exact h.sign_cost K
  have h₁ : (if s then scaledC (fun _=>1) K else scaledV variableTest K) ≤
      ENNReal.ofReal ((2*slope+1)*ε) := by
    cases s
    · exact hv.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by linarith only [slope_pos]) hε.le))
    · exact hc
  have hp := (remove_cost K s).trans (mul_le_mul_right (mul_le_mul_right
    ((gapAlong_bound K s).trans (mul_le_mul_right h₁ _)) _) _)
  refine he.trans ((mul_le_mul_right ((payAt_triangle _ _ _).trans (add_le_add (ha s) hp)) _).trans_eq ?_)
  have hn : 0 ≤ 2*slope+1 := by linarith only [slope_pos]
  rw [ENNReal.ofReal_mul hn,singleCost,mul_assoc,add_mul,one_mul]
  simp only [mul_assoc]

#print axioms real_cost
end Response.SATModel.ReverseReport
