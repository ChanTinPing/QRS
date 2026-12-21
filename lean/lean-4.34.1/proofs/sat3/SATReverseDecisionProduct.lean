module

public import SATReverseDecisionBlend
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

def pay (n : ℕ) (b : Bool) (μ : Measure A) (a : A → UnitInterval) :=
  ∫ q, gain n (if b then 1 else 0) (a q).val ∂μ

theorem pay_int (n : ℕ) (b : Bool) (μ : Measure A) [IsFiniteMeasure μ]
    {a : A → UnitInterval} (ha : Measurable a) :
    Integrable (fun q=>gain n (if b then 1 else 0) (a q).val) μ :=
  gain_integrable μ n (measurable_const (a:=⟨if b then 1 else 0,by cases b <;> simp⟩)) ha

theorem pay0_int (n : ℕ) (μ : Measure A) [IsFiniteMeasure μ]
    {a : A → UnitInterval} (ha : Measurable a) :
    Integrable (fun q=>gain n 0 (a q).val) μ := pay_int n false μ ha
theorem pay1_int (n : ℕ) (μ : Measure A) [IsFiniteMeasure μ]
    {a : A → UnitInterval} (ha : Measurable a) :
    Integrable (fun q=>gain n 1 (a q).val) μ := pay_int n true μ ha

theorem pay_abs (n : ℕ) (b : Bool) (μ : Measure A) [IsProbabilityMeasure μ]
    (a : A → UnitInterval) : |pay n b μ a| ≤ n + (1:ℝ) := by
  rw [pay,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun q=>by
    rw [Real.norm_eq_abs];exact gain_bound n (by cases b <;> simp) (a q).property) |>.trans_eq (by simp)

def trial (n : ℕ) (x y : UnitInterval) (R : Bool → Bool → Measure A) (a : A → UnitInterval) :=
  pairBlend x y (fun i j=>pay n (i && j) (R i j) a)

def parallel (R : Bool → ProbabilityMeasure A) (S : Bool → ProbabilityMeasure B) :=
  fun i j=>(R i : Measure A).prod (S j : Measure B)

def join (R : Bool → ProbabilityMeasure A) :=
  fun i j=>(R (i && j) : Measure A)

theorem trial_join (n : ℕ) (x y : UnitInterval) (R : Bool → ProbabilityMeasure A)
    {a : A → UnitInterval} (ha : Measurable a) :
    trial n x y (join R) a =
      objective n (soup (SAT.mult x y) R) (selected (SAT.mult x y) R) a := by
  rw [objective,soup_int _ R (fun _=>pay0_int n _ ha),selected_int,
    integral_sub (pay1_int n _ ha) (pay0_int n _ ha)]
  simp only [trial,pairBlend,join,blend,pay,SAT.mult,Bool.true_and,Bool.false_and,
    Bool.false_eq_true,ite_false,ite_true]
  ring

theorem trial_parallel (n : ℕ) (x y : UnitInterval) (R : Bool → ProbabilityMeasure A)
    (S : Bool → ProbabilityMeasure B)
    {a : A × B → UnitInterval} (ha : Measurable a) :
    trial n x y (parallel R S) a =
      objective n ((soup x R).prod (soup y S)) ((selected x R).prod (selected y S)) a := by
  rw [objective,duo_int _ _ R S (fun _ _=>pay0_int n _ ha),
    selected,selected,Measure.prod_smul_left,Measure.prod_smul_right,integral_smul_measure,
    integral_smul_measure,ENNReal.toReal_ofReal x.property.1,ENNReal.toReal_ofReal y.property.1,
    integral_sub (pay1_int n _ ha) (pay0_int n _ ha)]
  simp only [trial,pairBlend,parallel,blend,pay,Bool.true_and,Bool.false_and,
    Bool.false_eq_true,ite_false,ite_true]
  ring

#print axioms trial_join
#print axioms trial_parallel
end Response.SATModel.ReverseReport.Cavity
