module

public import SATReverseCommonIntegration
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}

def spanFactor (s : Bool) : ℝ≥0∞ :=
  if s then variableCavityRecordLaw (vSignal ⁻¹' {false}) *
    variableCavityRecordLaw (vSignal ⁻¹' {true})
  else clauseCavityRecordLaw (cSignal ⁻¹' {false}) *
    clauseCavityRecordLaw (cSignal ⁻¹' {true})

theorem spanFactor_ne (s : Bool) : spanFactor s ≠ 0 := by
  cases s
  · exact mul_ne_zero (cSignal_pos _) (cSignal_pos _)
  · exact mul_ne_zero (vSignal_pos _) (vSignal_pos _)

def vExcess (K : HalfReader d) (x : VariableLabel d) :=
  if x.2 then 0 else (ENNReal.ofReal (variableGap K x.1) - variableEnvelope K x)
def cExcess (K : HalfReader d) (y : ClauseLabel d) :=
  if y.2 then 0 else (ENNReal.ofReal (clauseGap K y.1) - clauseEnvelope K y)

theorem signed_paid (g : SignedLiteralEdgeReport d → ℝ≥0∞)
    (p : VariableRecord × ClauseRecord)
    (h : vSignal p.1=false ∨ cSignal p.2=false) (u : Bool) :
    g (edgePoint d u p) ≤ paidPoint d g p := by
  have hg : g (edgePoint d u p) ≤ g (edgePoint d false p) + g (edgePoint d true p) := by
    cases u
    · exact le_add_of_nonneg_right bot_le
    · exact le_add_of_nonneg_left bot_le
  exact hg.trans (le_mul_of_one_le_left bot_le (weight_live p h))

theorem sign_price {L : Bool → Bool → ProbabilityMeasure (Output d)} {v w : ℝ≥0∞}
    (h : ∀ u,ENNReal.ofReal (gapSign L u) ≤ w + v) :
    ENNReal.ofReal (gap L) - v ≤ w := by
  apply tsub_le_iff_right.mpr
  unfold gap
  rcases le_total (gapSign L false) (gapSign L true) with hh|hh
  · rw [max_eq_right hh]
    exact h true
  · rw [max_eq_left hh]
    exact h false

theorem FullReader.vExcess_le (E : FullReader Γ) (K : HalfReader d)
    (v : VariableRecord) (hp : variableCavityRecordLaw (variableLabelCell d (literalVariableLabel d v))≠0) :
    spanFactor false * vExcess K (literalVariableLabel d v) ≤
      2 * ∫⁻ c,paidPoint d (loopError E K false) (v,c) ∂clauseCavityRecordLaw := by
  cases hv : vSignal v
  case true =>
    have h : (literalVariableLabel d v).2=true := hv
    simp [vExcess,h]
  case false =>
    let x := actualShapeReport d v.1
    have he : literalVariableLabel d v=(x,false) := Prod.ext rfl hv
    rw [he] at hp ⊢
    refine compare_bits clauseCavityRecordLaw cSignal_meas
      ((paidPoint_meas _ _).comp (measurable_const.prodMk measurable_id)) ?_
    intro c c' hc hc'
    rw [vExcess,ite_eq_right (by simp)]
    refine sign_price (L:=fun s=>forwardVar K s (x,false)) fun u=>?_
    exact (E.variable_loop K (edgePoint d u (v,c)) (edgePoint d u (v,c')) rfl rfl hc hc' he he hp).trans
      (add_le_add (add_le_add (signed_paid _ (v,c) (.inl hv) u)
        (signed_paid _ (v,c') (.inl hv) u)) le_rfl)

theorem FullReader.cExcess_le (E : FullReader Γ) (K : HalfReader d)
    (c : ClauseRecord) (hp : clauseCavityRecordLaw (clauseLabelCell d (literalClauseLabel d c))≠0) :
    spanFactor true * cExcess K (literalClauseLabel d c) ≤
      2 * ∫⁻ v,paidPoint d (loopError E K true) (v,c) ∂variableCavityRecordLaw := by
  cases hc : cSignal c
  case true =>
    have h : (literalClauseLabel d c).2=true := hc
    simp [cExcess,h]
  case false =>
    let y := (actualShapeReport d c.1.1,actualShapeReport d c.1.2)
    have he : literalClauseLabel d c=(y,false) := Prod.ext rfl hc
    rw [he] at hp ⊢
    refine compare_bits variableCavityRecordLaw vSignal_meas
      ((paidPoint_meas _ _).comp (measurable_id.prodMk measurable_const)) ?_
    intro v v' hv hv'
    rw [cExcess,ite_eq_right (by simp)]
    refine sign_price (L:=fun s=>forwardCla K s (y,false)) fun u=>?_
    exact (E.clause_loop K (edgePoint d u (v,c)) (edgePoint d u (v',c)) rfl rfl hv hv' he he hp).trans
      (add_le_add (add_le_add (signed_paid _ (v,c) (.inr hc) u)
        (signed_paid _ (v',c) (.inr hc) u)) le_rfl)

#print axioms FullReader.vExcess_le
#print axioms FullReader.cExcess_le
end Response.SATModel.ReverseReport
