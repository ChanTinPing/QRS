module

public import SATReversePairWeighted
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}


open NorthRoundState

theorem mean_payment (G : PairHalf → ℝ) (hm : Measurable G) (hg : ∀ p,G p ∈ Icc 0 1) :
    clausePayment bareRound wholeBareLaw G =
      Boundary.rate * (∫ p,insertedMean (pairY p)*G p ∂wholeBareLaw.prod wholeBareLaw) := by
  let f := fun q : WholeHalf × PairHalf => insertedWeight bareRound q.1 (pairY q.2) * G q.2
  have hf : Measurable f := ((insertedWeight_measurable bareRound).comp
    (measurable_fst.prodMk (pairY_meas.comp measurable_snd))).mul (hm.comp measurable_snd)
  have hi : Integrable f (wholeBareLaw.prod (wholeBareLaw.prod wholeBareLaw)) :=
    integrable_unit_variable _ hf (fun q=>by
      have h := insertedWeight_range bareRound q.1 (pairY_mem q.2)
      exact ⟨mul_nonneg h.1 (hg q.2).1,(mul_le_of_le_one_right h.1 (hg q.2).2).trans h.2⟩)
  change Boundary.rate * (∫ s,∫ p,f (s,p) ∂wholeBareLaw.prod wholeBareLaw ∂wholeBareLaw) = _
  rw [integral_integral_swap hi]
  simp only [f,integral_mul_const,insertedMean]

theorem rate_nonneg_actual : 0 ≤ Boundary.rate := by
  change 0 ≤ 3*Boundary.density/2
  exact div_nonneg (mul_nonneg (by norm_num) Boundary.density_pos.le) (by norm_num)

theorem clausePayment_nonneg (G : PairHalf → ℝ) (hg : ∀ p,G p ∈ Icc 0 1) :
    0 ≤ clausePayment bareRound wholeBareLaw G :=
  mul_nonneg rate_nonneg_actual (integral_nonneg fun s=>integral_nonneg fun p=>
    mul_nonneg (insertedWeight_range bareRound s (pairY_mem p)).1 (hg p).1)

theorem pairPayment_weight (G : PairHalf → ℝ) (hm : Measurable G) (hg : ∀ p,G p ∈ Icc 0 1) :
    ENNReal.ofReal Boundary.rate * pairPayment clauseTest G =
      ENNReal.ofReal (clausePayment bareRound wholeBareLaw G) := by
  have hunit (p : PairHalf) : insertedMean (pairY p)*G p ∈ Icc 0 1 := by
    have h := insertedMean_range (pairY_mem p)
    exact ⟨mul_nonneg h.1 (hg p).1,(mul_le_of_le_one_right h.1 (hg p).2).trans h.2⟩
  have hi : Integrable (fun p=>insertedMean (pairY p)*G p) (wholeBareLaw.prod wholeBareLaw) :=
    integrable_unit_variable (wholeBareLaw.prod wholeBareLaw)
    ((insertedMean_meas.comp pairY_meas).mul hm) hunit
  rw [mean_payment G hm hg,ENNReal.ofReal_mul rate_nonneg_actual,
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun p=>(hunit p).1)]
  congr 1
  apply lintegral_congr
  intro p
  rw [← mul_assoc,← ENNReal.ofReal_mul (clauseTest_range (pairY_mem p)).1,
    clauseTest,div_mul_cancel₀ _ (sub_pos.mpr (pairY_mem p).2).ne',
    ENNReal.ofReal_mul (insertedMean_range (pairY_mem p)).1]

theorem transfer_clause (K : HalfReader d) {ε : ℝ} (hε : 0<ε)
    (he : scaledC clauseTest K ≤ paidC clauseTest K + ENNReal.ofReal ε) :
    clausePayment bareRound wholeBareLaw (realClauseGap K) ≤
      clausePayment bareRound wholeBareLaw (clauseStep bareRound (realVariableGap K)) +
        Boundary.rate * ε := by
  have hv : ∀ p,realVariableGap K p ∈ Icc 0 1 := fun _=>gap_range _
  have hc : ∀ p,realClauseGap K p ∈ Icc 0 1 := fun _=>gap_range _
  have hq := clauseStep_unit _ hv
  have hp := clausePayment_nonneg _ hq
  have ha := mul_le_mul_right he (ENNReal.ofReal Boundary.rate)
  rw [mul_add,scaledC_eq K clauseTest_meas,paidC_eq K clauseTest_meas,
    pairPayment_weight _ (measure_gapC K) hc,
    pairPayment_weight _ (clauseStep_meas _ (measure_gapV K)) hq,
    ← ENNReal.ofReal_mul rate_nonneg_actual,
    ← ENNReal.ofReal_add hp (mul_nonneg rate_nonneg_actual hε.le)] at ha
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hp (mul_nonneg rate_nonneg_actual hε.le))).mp ha

#print axioms transfer_clause
end Response.SATModel.ReverseReport
