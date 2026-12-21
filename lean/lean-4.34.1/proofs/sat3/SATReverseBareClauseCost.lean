module

public import SATReversePairMean
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}


theorem plain_clause_bound (D : WholeHalf → ℝ) (hD : ∀ x,D x ∈ Icc 0 1)
    (p : PairHalf) :
    (1-pairY p) * clauseStep bareRound D p ≤
      zeroWeight bareRound p.1 * D p.1 + zeroWeight bareRound p.2 * D p.2 := by
  have hx := bareRound.U_range p.1
  have hz := bareRound.U_range p.2
  have hp := sub_pos.mpr (product_field hx hz).2
  have h₁ : bareRound.U p.2*(1-bareRound.U p.1) ≤ zeroWeight bareRound p.1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hx.2.le) hz.2.le).trans (zeroWeight_range _ _).1
  have h₂ : bareRound.U p.1*(1-bareRound.U p.2) ≤ zeroWeight bareRound p.2 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hz.2.le) hx.2.le).trans (zeroWeight_range _ _).1
  unfold clauseStep turn pairY
  rw [mul_comm (bareRound.U p.2) (bareRound.U p.1),mul_add,← mul_assoc,← mul_assoc,
    mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (hD p.1).1)
    (mul_le_mul_of_nonneg_right h₂ (hD p.2).1)

theorem unweightedC_le (K : HalfReader d) :
    paidC (fun _=>1) K ≤ scaledV variableTest K + scaledV variableTest K := by
  let D := realVariableGap K
  have hD : ∀ x,D x ∈ Icc 0 1 := fun _=>gap_range _
  let g := fun x=>ENNReal.ofReal (zeroWeight bareRound x * D x)
  have hm : Measurable g := ((bareRound.measWitness.mul
    (measurable_const.sub bareRound.measU)).mul (measure_gapV K)).ennreal_ofReal
  have hv : scaledV variableTest K = ∫⁻ x,g x ∂wholeBareLaw := by
    rw [scaledV_eq,variablePayment,ofReal_integral_eq_lintegral_ofReal
      (paid_variable_integrable bareRound wholeBareLaw D (measure_gapV K) hD)
      (.of_forall fun x=>(paid_variable_unit bareRound D hD x).1)]
  have h₁ : MeasurePreserving Prod.fst (wholeBareLaw.prod wholeBareLaw) wholeBareLaw :=
    measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (wholeBareLaw.prod wholeBareLaw) wholeBareLaw :=
    measurePreserving_snd
  have hs : (∫⁻ p : PairHalf,g p.1+g p.2 ∂wholeBareLaw.prod wholeBareLaw) =
      (∫⁻ x,g x ∂wholeBareLaw)+(∫⁻ x,g x ∂wholeBareLaw) := by
    have hgm : Measurable (fun p : PairHalf=>g p.1) := hm.comp measurable_fst
    rw [lintegral_add_left hgm]
    exact congrArg₂ (· + ·) (h₁.lintegral_comp hm) (h₂.lintegral_comp hm)
  rw [paidC_eq K measurable_const,pairPayment,hv,← hs]
  refine lintegral_mono (fun p=>?_ )
  simp only [ENNReal.ofReal_one,one_mul,g]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (pairY_mem p).2.le),
    ← ENNReal.ofReal_add (paid_variable_unit bareRound D hD p.1).1
      (paid_variable_unit bareRound D hD p.2).1]
  exact ENNReal.ofReal_le_ofReal (plain_clause_bound D hD p)

#print axioms unweightedC_le
end Response.SATModel.ReverseReport
