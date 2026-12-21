module

public import SATReverseClauseSignalCost
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}


def pairPayment (W : ℝ → ℝ) (G : PairHalf → ℝ) :=
  ∫⁻ p,ENNReal.ofReal (W (pairY p)) *
    (ENNReal.ofReal (1-pairY p) * ENNReal.ofReal (G p)) ∂wholeBareLaw.prod wholeBareLaw

theorem pairPayment_eq (W : ℝ → ℝ) (hW : Measurable W)
    {F : ClauseRecord → ℝ≥0∞} (hF : Measurable F)
    (G : PairHalf → ℝ)
    (hG : ∀ p : PairHalf, ValidMarkedHalf p.1 → ValidMarkedHalf p.2 →
      (∫⁻ r,F (p,r) ∂pairKernel p) = ENNReal.ofReal (1-pairY p) * ENNReal.ofReal (G p)) :
    (∫⁻ x,ENNReal.ofReal (W (clauseFieldLive x)) * F x ∂clauseCavityRecordLaw) =
      pairPayment W G := by
  have hm : Measurable (fun x=> ENNReal.ofReal (W (clauseFieldLive x)) * F x) :=
    (hW.comp cMeasure).ennreal_ofReal.mul hF
  rw [clauseCavityRecordLaw,Measure.lintegral_compProd hm,pairPayment]
  apply lintegral_congr_ae
  filter_upwards [validMarkedPair] with p hp
  simp only [Kernel.parallelComp_apply,cRaw p _ hp.1 hp.2]
  have hmf : Measurable (fun r=>F (p,r)) := hF.comp measurable_prodMk_left
  rw [lintegral_const_mul _ hmf]
  exact congrArg (ENNReal.ofReal (W (pairY p)) * ·) (hG p hp.1 hp.2)

theorem scaledC_eq (K : HalfReader d) {W : ℝ → ℝ} (hW : Measurable W) :
    scaledC W K = pairPayment W (realClauseGap K) :=
  pairPayment_eq W hW (F:=fun x=>forwardC K (literalClauseLabel d x))
    ((measurable_of_countable (forwardC K)).comp (literalClauseLabel_measurable d)) _ (cMiss K)

theorem paidC_eq (K : HalfReader d) {W : ℝ → ℝ} (hW : Measurable W) :
    paidC W K = pairPayment W (clauseStep bareRound (realVariableGap K)) :=
  pairPayment_eq W hW (F:=fun x=>miss (cSignal x) (clausePay K x))
    (miss_meas cSignal_meas (clausePay_measurable K)) _ (cPay K)

theorem pairY_meas : Measurable pairY :=
  (bareRound.measU.comp measurable_fst).mul (bareRound.measU.comp measurable_snd)

theorem clauseStep_unit (D : WholeHalf → ℝ) (hD : ∀ x,D x ∈ Icc 0 1)
    (p : PairHalf) : clauseStep bareRound D p ∈ Icc 0 1 := by
  have hx := bareRound.U_range p.1
  have hz := bareRound.U_range p.2
  have h₁ := (turn_range hx hz).1
  have h₂ := (turn_range hz hx).1
  refine ⟨add_nonneg (mul_nonneg h₁ (hD p.1).1) (mul_nonneg h₂ (hD p.2).1),
    (add_le_add (mul_le_of_le_one_right h₁ (hD p.1).2)
      (mul_le_of_le_one_right h₂ (hD p.2).2)).trans ?_⟩
  have hp := sub_pos.mpr (product_field hx hz).2
  unfold turn
  rw [mul_comm (bareRound.U p.2) (bareRound.U p.1),←add_div,div_le_iff₀ hp]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr hz.2.le)]

theorem clauseStep_meas (D : WholeHalf → ℝ) (hD : Measurable D) :
    Measurable (clauseStep bareRound D) := by
  have hU := bareRound.measU
  unfold clauseStep turn
  fun_prop

#print axioms scaledC_eq
#print axioms paidC_eq
end Response.SATModel.ReverseReport
