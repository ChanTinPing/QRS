module

public import SATReverseSignOnReply
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}


theorem gamma_gap (L : Bool → Bool → ProbabilityMeasure (Output d)) (u i : Bool) :
    localTV (L u i) (L u false) ≤ ENNReal.ofReal (gap L) := by
  cases i
  · rw [localTV_refl]; exact bot_le
  · exact (localTV_rev _ _).trans (ENNReal.ofReal_le_ofReal (gap_upper L u))

def gapAlong (K : HalfReader d) (s : Bool) (p : VariableRecord × ClauseRecord) :=
  if s then forwardC K (literalClauseLabel d p.2) else forwardV K (literalVariableLabel d p.1)

theorem gap_covers (K : HalfReader d) (s u : Bool) (p : VariableRecord × ClauseRecord)
    (hOK : (joinActualEdge p).2 ∈ allFalseMarksᶜ) :
    localTV (canonical K s (edgePoint d u p)) (dropBit K s (edgePoint d u p)) ≤
      gapAlong K s p := by
  have he : vSignal p.1=true → cSignal p.2=true → False := fun a b=>
    hOK ⟨a,Bool.and_eq_true_iff.mp b⟩
  cases s
  · change localTV (forwardVar K u (literalVariableLabel d p.1) (cSignal p.2))
      (forwardVar K u (literalVariableLabel d p.1) false) ≤
      miss (vSignal p.1) (ENNReal.ofReal (realVariableGap K p.1.1))
    change localTV (forwardVar K u (actualShapeReport d p.1.1,vSignal p.1) (cSignal p.2))
      (forwardVar K u (actualShapeReport d p.1.1,vSignal p.1) false) ≤ _
    cases hi : vSignal p.1
    · exact gamma_gap (fun t=>forwardVar K t (actualShapeReport d p.1.1,false)) u (cSignal p.2)
    · rw [Bool.eq_false_iff.mpr (he hi),localTV_refl]
      exact bot_le
  · let y := (actualShapeReport d p.2.1.1,actualShapeReport d p.2.1.2)
    change localTV (forwardCla K u (y,cSignal p.2) (vSignal p.1))
      (forwardCla K u (y,cSignal p.2) false) ≤
      miss (cSignal p.2) (ENNReal.ofReal (realClauseGap K p.2.1))
    cases hj : cSignal p.2
    · exact gamma_gap (fun t=>forwardCla K t (y,false)) u (vSignal p.1)
    · rw [Bool.eq_false_iff.mpr (fun h=>he h hj),localTV_refl]
      exact bot_le

def opposing (s : Bool) (p : VariableRecord × ClauseRecord) :=
  if s then ENNReal.ofReal (variableFieldInv p.1) else ENNReal.ofReal (clauseFieldInv p.2)

theorem reciprocal_le (s : Bool) (p : VariableRecord × ClauseRecord)
    (hV : variableFieldVal p.1 ∈ Ico 0 1) (hC : clauseFieldVal p.2 ∈ Ico 0 1)
    (hOK : (joinActualEdge p).2 ∈ allFalseMarksᶜ) :
    edgeReadWeight p ≤ opposing s p := by
  rw [edgeReadWeight,edgeReciprocal,indicator_of_mem hOK,edgeNormalizer]
  change (ENNReal.ofReal (1-(p.1.1 0).val*(p.2.1.1 0).val*(p.2.1.2 0).val))⁻¹ ≤ _
  rw [mul_assoc]
  change (ENNReal.ofReal (1-variableFieldVal p.1*clauseFieldVal p.2))⁻¹ ≤ _
  cases s
  · change _ ≤ ENNReal.ofReal ((1-(interiorized clauseFieldVal p.2).val)⁻¹)
    rw [interiorized_eq hC,ENNReal.ofReal_inv_of_pos (sub_pos.mpr hC.2)]
    exact ENNReal.inv_le_inv.mpr
      (ENNReal.ofReal_le_ofReal (sub_le_sub_left (mul_le_of_le_one_left hC.1 hV.2.le) _))
  · change _ ≤ ENNReal.ofReal ((1-(interiorized variableFieldVal p.1).val)⁻¹)
    rw [interiorized_eq hV,ENNReal.ofReal_inv_of_pos (sub_pos.mpr hV.2)]
    exact ENNReal.inv_le_inv.mpr
      (ENNReal.ofReal_le_ofReal (sub_le_sub_left (mul_le_of_le_one_right hV.1 hC.2.le) _))

theorem remove_cost (K : HalfReader d) (s : Bool) :
    payAt (canonical K s) (dropBit K s) ≤ baseFactor *
      (2 * ∫⁻ p,opposing s p * gapAlong K s p ∂variableCavityRecordLaw.prod clauseCavityRecordLaw) := by
  rw [payAt,common_integral,←lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠∞)]
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae variableFieldVal_interior,
    Measure.quasiMeasurePreserving_snd.ae clauseFieldVal_interior] with p hv hc
  by_cases ho : (joinActualEdge p).2 ∈ allFalseMarksᶜ
  · rw [paidPoint,two_mul,←mul_add]
    exact (mul_le_mul_left (reciprocal_le s p hv hc ho) _).trans
      (mul_le_mul_right (add_le_add (gap_covers K s false p ho) (gap_covers K s true p ho)) _)
  · rw [paidPoint,edgeReadWeight,edgeReciprocal,indicator_of_notMem ho,zero_mul]
    exact bot_le

#print axioms remove_cost
end Response.SATModel.ReverseReport
