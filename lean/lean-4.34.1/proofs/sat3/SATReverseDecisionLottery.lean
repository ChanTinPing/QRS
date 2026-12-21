module

public import SATReverseCommonDecision
public import SATReverseDecisionProduct
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] (R : X→Measure A) [∀ x, IsProbabilityMeasure (R x)]

def tickets (w : X→ℝ) :=
  Measure.sum fun x=>(μ {x} * ENNReal.ofReal (w x)) • R x

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
theorem bounded_reward {g : A→ℝ} {c : ℝ}
    (hb : ∀ a, |g a| ≤ c) (x : X) :
    |∫ a,g a ∂R x| ≤ c := by
  rw [←Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (.of_forall fun a=>by rw [Real.norm_eq_abs];exact hb a)).trans_eq
    (by simp)

theorem ticket_int {g : A→ℝ} {c : ℝ}
    (_hg : Measurable g) (hb : ∀ a, |g a| ≤ c)
    {w : X→ℝ} {C : ℝ} (hw : ∀ x,w x ∈ Icc 0 C) :
    Integrable (fun x=>w x * ∫ a,g a ∂R x) μ := by
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (C*c) (.of_forall fun x=>?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw x).1]
  exact mul_le_mul (hw x).2 (bounded_reward R hb x) (abs_nonneg _) ((hw x).1.trans (hw x).2)

theorem ticket_value {g : A→ℝ} {c : ℝ}
    (hg : Measurable g) (hb : ∀ a, |g a| ≤ c)
    {w : X→ℝ} {C : ℝ} (hw : ∀ x,w x ∈ Icc 0 C) :
    (∫ a,g a ∂tickets μ R w) = ∫ x,w x * (∫ a,g a ∂R x) ∂μ := by
  have hT : (∑' x,μ {x}) < ∞ := by
    have hi : (∫⁻ _x,(1:ℝ≥0∞) ∂μ)<∞ := by rw [lintegral_const,one_mul];exact measure_lt_top _ _
    simpa only [lintegral_countable',one_mul] using hi
  let hi : IsFiniteMeasure (tickets μ R w) :=
    row_sum_finite (μ:=R) (x:=fun t=>ENNReal.ofReal (w t)) hT ENNReal.ofReal_ne_top
      (fun x=>ENNReal.ofReal_le_ofReal (hw x).2) (fun _ _=>measure_univ)
  have hu : Integrable g (tickets μ R w) :=
    Integrable.of_bound hg.aestronglyMeasurable c (.of_forall fun x=>by rw [Real.norm_eq_abs];exact hb x)
  rw [tickets] at hu ⊢
  rw [integral_sum_measure hu,integral_countable (ticket_int μ R hg hb hw)]
  refine tsum_congr fun x=>?_
  rw [integral_smul_measure,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hw x).1,smul_eq_mul,
    smul_eq_mul,Measure.real,mul_assoc]

theorem ticket_objective (n : ℕ) (b : X→Bool)
    {w : X→ℝ} {C : ℝ} (hw : ∀ x,w x ∈ Icc 0 C)
    {a : A→UnitInterval} (ha : Measurable a) :
    objective n (tickets μ R w) (tickets μ R (fun x=>if b x then w x else 0)) a =
      ∫ x,w x * pay n (b x) (R x) a ∂μ := by
  have hv (x : X) : (if b x then w x else 0) ∈ Icc (0:ℝ) C := by
    split
    · exact hw x
    · exact ⟨le_rfl,(hw x).1.trans (hw x).2⟩
  have hg (p : ℝ) : Measurable (fun q=>gain n p (a q).val) :=
    (gain_cont n).measurable.comp (measurable_const.prodMk ha.subtypeVal)
  have h₀ (q : A) := gain_bound n (p:=0) ⟨le_rfl,zero_le_one⟩ (a q).property
  have h₁ (q : A) := gain_bound n (p:=1) ⟨zero_le_one,le_rfl⟩ (a q).property
  have he (q : A) : |gain n 1 (a q).val-gain n 0 (a q).val| ≤ ((n:ℝ)+1)+((n:ℝ)+1) :=
    (abs_sub _ _).trans (add_le_add (h₁ q) (h₀ q))
  have hm : Measurable (fun q=>gain n 1 (a q).val-gain n 0 (a q).val) := (hg 1).sub (hg 0)
  rw [objective,ticket_value μ R (hg 0) h₀ hw,ticket_value μ R hm he hv,
    ←integral_add (ticket_int μ R (hg 0) h₀ hw) (ticket_int μ R hm he hv)]
  refine integral_congr_ae (.of_forall fun x=>?_)
  dsimp only
  rw [integral_sub (pay1_int n (R x) ha) (pay0_int n (R x) ha),pay]
  cases b x <;> simp
  ring

#print axioms ticket_objective
end Response.SATModel.ReverseReport.Cavity
