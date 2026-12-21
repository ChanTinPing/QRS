module

public import SATReverseSplitWitness
@[expose] public section

/-! Integrating both possible physical forward endpoints by swapping
the children of the same ordered pair. It is the product of the
marked response and the *zero* mass which is bounded. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Response.ER Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

variable {Ω : Type} [MeasurableSpace Ω]

open NorthRoundState

variable (T : NorthRoundState Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem integrate_unit_marks (G : Ω → ℝ) (hm : Measurable G) (hunit : ∀ x s z,G x*T.pointwiseResponse (T.U x) s z ∈ Icc 0 1) :
    Boundary.rate*(∫ s,∫ p,T.twoMarks G (s,p) ∂μ.prod μ ∂μ) =
      ∫ x,G x*T.roundOperator μ x ∂μ := by
  have hh (s : Ω) : Integrable (T.markWeight G s) (μ.prod μ) := by
    have hp : Measurable (fun p : Ω × Ω => (s,p)) := measurable_const.prodMk measurable_id
    have hf : Measurable (T.markWeight G s) := by
      simpa only [Function.comp_def] using (T.measurable_markWeight G hm).comp hp
    exact integrable_unit_variable _ hf (fun p => hunit p.1 s p.2)
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm : Ω × Ω ≃ᵐ Ω × Ω) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have hpair (s : Ω) : (∫ p,T.twoMarks G (s,p) ∂μ.prod μ) =
      2*(∫ p,T.markWeight G s p ∂μ.prod μ) := by
    have hi : Integrable (fun p : Ω × Ω => T.markWeight G s p.swap) (μ.prod μ) :=
      hswap.integrable_comp_of_integrable (hh s)
    change (∫ p,T.markWeight G s p+T.markWeight G s p.swap ∂μ.prod μ) = _
    have he : (∫ p,T.markWeight G s p.swap ∂μ.prod μ) = ∫ p,T.markWeight G s p ∂μ.prod μ :=
      hswap.integral_comp' (T.markWeight G s)
    rw [integral_add (hh s) hi,he,two_mul]
  let f := fun p : Ω × (Ω × Ω) => T.markWeight G p.1 p.2
  have hsec (s : Ω) : (∫ p,f (s,p) ∂μ.prod μ) = ∫ x,∫ z,f (s,(x,z)) ∂μ ∂μ :=
    integral_prod _ (hh s)
  have hfm : Measurable f := T.measurable_markWeight G hm
  have swapMeas : Measurable (fun p : (Ω × Ω) × Ω => f (p.1.1,(p.1.2,p.2))) :=
    hfm.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hFI : Integrable (fun p : Ω × Ω => ∫ z,f (p.1,(p.2,z)) ∂μ) (μ.prod μ) :=
    integrable_unit_variable _ swapMeas.stronglyMeasurable.integral_prod_right'.measurable (fun p =>
      ⟨integral_nonneg (fun z => (hunit p.2 p.1 z).1),
        (integral_mono (integrable_unit_variable _
          ((T.measurable_markWeight G hm).comp (measurable_const.prodMk
            (measurable_const.prodMk measurable_id)))
          (fun z => hunit p.2 p.1 z))
          (integrable_const 1) (fun z => (hunit p.2 p.1 z).2)).trans_eq (by simp)⟩)
  simp_rw [hpair,integral_const_mul,show ∀ s,(∫ p,T.markWeight G s p ∂μ.prod μ) =
    ∫ x,∫ z,f (s,(x,z)) ∂μ ∂μ from hsec]
  rw [integral_integral_swap hFI]
  rw [← mul_assoc,show Boundary.rate*2=3*avDensity by change 3*Boundary.density/2*2=3*Boundary.density; ring]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
  simp only [f,markWeight,integral_const_mul,roundOperator,NorthRoundState.response]
  ring

def sideMass (D : Ω → ℝ) (x : Ω) := (1-T.U x)*D x

def clauseStep (D : Ω → ℝ) (p : Ω × Ω) :=
  turn (T.U p.1) (T.U p.2)*D p.1 + turn (T.U p.2) (T.U p.1)*D p.2

def clausePayment (C : Ω × Ω → ℝ) :=
  Boundary.rate * (∫ s,∫ p,insertedWeight T s (T.U p.1 * T.U p.2)*C p ∂μ.prod μ ∂μ)

def variablePayment (D : Ω → ℝ) :=
  ∫ x,zeroWeight T x * D x ∂μ

theorem split_pair (D : Ω → ℝ) (s : Ω) (p : Ω × Ω) :
    insertedWeight T s (T.U p.1 * T.U p.2) * clauseStep T D p =
      (noAssignments T).twoMarks (sideMass T D) (s,p) := by
  unfold clauseStep
  rw [mul_add,split_mark T D s p.1 p.2]
  rw [mul_comm (T.U p.1) (T.U p.2),split_mark T D s p.2 p.1]
  rfl

theorem paid_swap (D : Ω → ℝ) (hm : Measurable D) (h : ∀ x,D x ∈ Icc 0 1) :
    clausePayment T μ (clauseStep T D) =
      ∫ x,sideMass T D x * (noAssignments T).roundOperator μ x ∂μ := by
  have hG : Measurable (sideMass T D) := (measurable_const.sub T.measU).mul hm
  unfold clausePayment
  simp_rw [split_pair]
  exact integrate_unit_marks (noAssignments T) μ _ hG
    (fun x s z=>marked_zero_unit T D h s x z)

#print axioms paid_swap
end Response.SATModel.ReverseReport
