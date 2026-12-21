module

public import SATReverseDecodedPair
public import SATReverseTensorTV
public import SATReverseDecisionTransport
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ} {Γ : SignedReports d}

def scale (n : ℕ) : ℝ := baseMiss⁻¹ * (2 * ((n:ℝ) + 1))

theorem scale_pos (n : ℕ) : 0 < scale n :=
  mul_pos (inv_pos.mpr baseMiss_pos) (by positivity)

def discrepancy (h : CountableFixed d Γ) (K : Arms d) (s : Bool) (x : Letter d) :=
  jointEventTV (h.reply s x : Measure (Output d)) (K.read s x : Measure (Output d))

def partGap (h : CountableFixed d Γ) (K : Arms d) (s : Bool) (i : Fin 3) (w : SignedClauseWorld) :=
  discrepancy h K s (ink d w i)

theorem partGap_int (h : CountableFixed d Γ) (K : Arms d) (s : Bool) (i : Fin 3) :
    Integrable (partGap h K s i) actualClauseSignedWordBase := by
  refine Integrable.of_bound ((measurable_of_countable (f:=discrepancy h K s)).comp
    (ink_preserving d i).measurable).aestronglyMeasurable 1 (.of_forall fun w=>?_)
  change ‖discrepancy h K s (ink d w i)‖ ≤ 1
  rw [Real.norm_eq_abs,discrepancy,abs_of_nonneg (jointEventTV_nonneg ..)]
  exact jointEventTV_le_one ..

theorem partGap_val (h : CountableFixed d Γ) (K : Arms d) (s : Bool) (i : Fin 3) :
    (∫ w,partGap h K s i w ∂actualClauseSignedWordBase) = reportError h K.read s := by
  change _ = ∫ x,discrepancy h K s x ∂signedActualEdgeLaw d
  rw [←(ink_preserving d i).map_eq,integral_map (ink_preserving d i).measurable.aemeasurable
    (measurable_of_countable (f:=discrepancy h K s)).aestronglyMeasurable]
  rfl

theorem pay_gap {A : Type} [MeasurableSpace A] (n j : ℕ) (x : Letter d)
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a : A→UnitInterval} (ha : Measurable a) :
    |credit j x * pay n (bit x) μ a - credit j x * pay n (bit x) ν a| ≤
      scale n * jointEventTV μ ν := by
  rw [←mul_sub,abs_mul,abs_of_nonneg (credit_mem j x).1,scale,mul_assoc]
  refine mul_le_mul (credit_mem j x).2 ?_ (abs_nonneg _) (inv_nonneg.mpr baseMiss_pos.le)
  exact decision_transport μ ν (by positivity : 0 ≤ (n:ℝ)+1) (pay_meas n _ ha)
    (fun q=>gain_bound n (by cases bit x <;> simp) (a q).property)

theorem ticket_bound {A : Type} [MeasurableSpace A] (n j : ℕ) (x : Letter d)
    (μ : Measure A) [IsProbabilityMeasure μ] (a : A→UnitInterval) :
    |credit j x * pay n (bit x) μ a| ≤ baseMiss⁻¹ * ((n:ℝ)+1) := by
  rw [abs_mul,abs_of_nonneg (credit_mem j x).1]
  exact mul_le_mul (credit_mem j x).2 (pay_abs ..) (abs_nonneg _) (inv_nonneg.mpr baseMiss_pos.le)

theorem receipt_int {A : Type} [MeasurableSpace A] (n j : ℕ) (i : Fin 3)
    (P : Triple d→Measure A) [∀ x, IsProbabilityMeasure (P x)] (a : Triple d → A→UnitInterval) :
    Integrable (fun w=>credit j (ink d w i) * pay n (bit (ink d w i))
      (P (ink d w)) (a (ink d w))) actualClauseSignedWordBase := by
  refine Integrable.of_bound ((measurable_of_countable
    (f:=fun x : Triple d=>credit j (x i)*pay n (bit (x i)) (P x) (a x))).comp
    (ink_meas d)).aestronglyMeasurable (baseMiss⁻¹ * ((n:ℝ)+1)) (.of_forall fun w=>?_)
  rw [Real.norm_eq_abs]
  exact ticket_bound ..

#print axioms pay_gap
#print axioms partGap_val
end Response.SATModel.ReverseReport.Cavity
