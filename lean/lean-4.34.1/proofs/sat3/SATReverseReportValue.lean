module

public import SATReverseDecisionRule
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {Q : Type} [MeasurableSpace Q]

def rateMeasure (μ : Measure Q) (p : Q → UnitInterval) :=
  μ.withDensity (fun q=>ENNReal.ofReal (p q).val)

theorem rateMeasure_prod {U : Type} [MeasurableSpace U] (μ : Measure Q) (ν : Measure U)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p : Q → UnitInterval} {q : U → UnitInterval} (hp : Measurable p) (hq : Measurable q) :
    rateMeasure (μ.prod ν) (fun t=>SAT.mult (p t.1) (q t.2)) =
      (rateMeasure μ p).prod (rateMeasure ν q) := by
  unfold rateMeasure
  rw [prod_withDensity hp.subtypeVal.ennreal_ofReal hq.subtypeVal.ennreal_ofReal]
  exact congrArg _ (funext fun z=>ENNReal.ofReal_mul (p z.1).property.1)

def objective (n : ℕ) (μ τ : Measure Q) (a : Q → UnitInterval) :=
  (∫ q,gain n 0 (a q).val ∂μ) + ∫ q,gain n 1 (a q).val-gain n 0 (a q).val ∂τ

theorem objective_eq (n : ℕ) (μ : Measure Q) [IsFiniteMeasure μ]
    {p a : Q → UnitInterval} (hp : Measurable p) (ha : Measurable a) :
    objective n μ (rateMeasure μ p) a = ∫ q,gain n (p q).val (a q).val ∂μ := by
  let p₀ : UnitInterval := ⟨0,le_rfl,zero_le_one⟩
  let p₁ : UnitInterval := ⟨1,zero_le_one,le_rfl⟩
  have h₀ := gain_integrable μ n (measurable_const (a:=p₀)) ha
  have h₁ := gain_integrable μ n (measurable_const (a:=p₁)) ha
  have hi : Integrable (fun q=>(p q).val * (gain n 1 (a q).val - gain n 0 (a q).val)) μ :=
    (h₁.sub h₀).bdd_mul (c:=1) hp.subtypeVal.aestronglyMeasurable
      (.of_forall fun q=>by rw [Real.norm_eq_abs,abs_of_nonneg (p q).property.1];exact (p q).property.2)
  unfold objective rateMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hp.subtypeVal.ennreal_ofReal
    (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (p _).property.1,smul_eq_mul]
  rw [← integral_add h₀ hi]
  exact integral_congr_ae (.of_forall fun q=>by
    dsimp only [p₀]
    rw [gain_linear n (p q).val]
    ring)

theorem objective_le (n : ℕ) (μ : Measure Q) [IsFiniteMeasure μ]
    {p a : Q → UnitInterval} (hp : Measurable p) (ha : Measurable a) :
    objective n μ (rateMeasure μ p) a ≤ ∫ q,(p q).val^n ∂μ := by
  rw [objective_eq n μ hp ha]
  have hs := gain_integrable μ n hp hp
  simp only [gain_self] at hs
  exact integral_mono (gain_integrable μ n hp ha) hs fun q=>
    gain_le n (p q).property.1 (a q).property.1

theorem objective_self (n : ℕ) (μ : Measure Q) [IsFiniteMeasure μ]
    {p : Q → UnitInterval} (hp : Measurable p) :
    objective n μ (rateMeasure μ p) p = ∫ q,(p q).val^n ∂μ := by
  simp only [objective_eq n μ hp hp,gain_self]

#print axioms rateMeasure_prod
#print axioms objective_le
#print axioms objective_self
end Response.SATModel.ReverseReport.Cavity
