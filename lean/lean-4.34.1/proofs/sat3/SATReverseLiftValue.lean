module

public import SATReverseReportValue
public import SATEnergyCavityCalibration
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER

variable {X Q : Type} [MeasurableSpace X] [MeasurableSpace Q]
  {p : X → UnitInterval} {R : X → Bool → ProbabilityMeasure Q}
  {M : Measure X} {ν : SAT.ChannelLaw}

def peak (n : ℕ) (μ τ : Measure Q) (r : ℝ) : Prop :=
  IsGreatest {v : ℝ | ∃ a : Q → UnitInterval, Measurable a ∧ objective n μ τ a = v} r

theorem peak_of_bayes (n : ℕ) (μ : Measure Q) [IsFiniteMeasure μ]
    (τ : Measure Q) {g : Q → UnitInterval} (hg : Measurable g)
    (h : rateMeasure μ g = τ) :
    peak n μ τ (∫ q,(g q).val^n ∂μ) := by
  subst τ
  refine ⟨⟨g,hg,objective_self n μ hg⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact objective_le n μ hg ha

def selected (x : UnitInterval) (r : Bool → ProbabilityMeasure Q) :=
  ENNReal.ofReal x.val • (r true : Measure Q)

theorem Lift.true_rate (L : Lift M p R ν) :
    ∀ᵐ x ∂M, rateMeasure (soup (p x) (R x)) (L.post x) = selected (p x) (R x) := by
  filter_upwards [L.bayes] with x hx
  ext T hT
  rw [rateMeasure,withDensity_apply _ hT]
  exact hx T hT

def Lift.value (L : Lift M p R ν) (n : ℕ) (x : X) :=
  ∫ q,(L.post x q).val^n ∂soup (p x) (R x)

theorem Lift.max (L : Lift M p R ν) (n : ℕ) :
    ∀ᵐ x ∂M, peak n (soup (p x) (R x)) (selected (p x) (R x)) (L.value n x) := by
  filter_upwards [L.true_rate] with x hx
  let := soup_prob (p x) (R x)
  exact peak_of_bayes n _ _ (L.measurable.comp measurable_prodMk_left) hx

theorem Lift.max_pair (L : Lift M p R ν) [IsProbabilityMeasure M] (n : ℕ) :
    ∀ᵐ z ∂M.prod M, peak n
      ((soup (p z.1) (R z.1)).prod (soup (p z.2) (R z.2)))
      ((selected (p z.1) (R z.1)).prod (selected (p z.2) (R z.2)))
      (L.value n z.1 * L.value n z.2) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae L.true_rate,
    Measure.quasiMeasurePreserving_snd.ae L.true_rate] with z hx hy
  let := soup_prob (p z.1) (R z.1)
  let := soup_prob (p z.2) (R z.2)
  have h₁ : Measurable (L.post z.1) := L.measurable.comp measurable_prodMk_left
  have h₂ : Measurable (L.post z.2) := L.measurable.comp measurable_prodMk_left
  have hm : Measurable (fun t : Q × Q=>SAT.mult (L.post z.1 t.1) (L.post z.2 t.2)) :=
    ((h₁.comp measurable_fst).subtypeVal.mul (h₂.comp measurable_snd).subtypeVal).subtype_mk
  rw [←hx,←hy,← rateMeasure_prod _ _ h₁ h₂]
  have h := peak_of_bayes n _ _ hm
    (rfl : rateMeasure ((soup (p z.1) (R z.1)).prod (soup (p z.2) (R z.2)))
      (fun t : Q × Q=>SAT.mult (L.post z.1 t.1) (L.post z.2 t.2)) = _)
  simp only [SAT.mult,mul_pow] at h
  unfold Lift.value
  rw [← integral_prod_mul]
  exact h

theorem Lift.mixed (L : Lift M p R ν) [IsProbabilityMeasure M]
    (hp : Measurable p) (hr : ReaderMeas R) (n j : ℕ) :
    SAT.mixed ν n j = ∫ x,L.value n x * (p x).val^j ∂M := by
  rw [SAT.mixed,L.int hp hr _ (by unfold SAT.mono;fun_prop)]
  simp only [SAT.mono,integral_mul_const,Lift.value]

#print axioms Lift.max
#print axioms Lift.max_pair
#print axioms Lift.mixed
end Response.SATModel.ReverseReport.Cavity
