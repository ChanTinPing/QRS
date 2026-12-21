module

public import SATEnergyMeasuredMarkedRelay
@[expose] public section

/-!
# Three real independent branches give exactly the paid relay integral

This is the actual product integral of the marked clause weight. The
root branch (from which the request comes) is counted exactly once.
Multiplication by 2λ is a later marked-slot count, not conditioning
the three branches to look independently successful.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge
open Filter MeasureTheory
namespace NorthRoundState
variable {Ω : Type*} [MeasurableSpace Ω] (T : NorthRoundState Ω)

theorem meas_pointwiseResponse :
    Measurable (fun p : Ω × (Ω × Ω) => T.pointwiseResponse (T.U p.1) p.2.1 p.2.2) := by
  have hm₁ : Measurable (fun p : Ω × (Ω × Ω) => p.1) := measurable_fst
  have hm₂ : Measurable (fun p : Ω × (Ω × Ω) => p.2.1) := measurable_fst.comp measurable_snd
  have hm₃ : Measurable (fun p : Ω × (Ω × Ω) => p.2.2) := measurable_snd.comp measurable_snd
  have h₁ := T.measU.comp hm₁
  have h₂ := T.measU.comp hm₂
  have h₃ := T.measU.comp hm₃
  have hC := T.measC.comp hm₂
  have hS := T.measSoft.comp hm₂
  have hF := T.measOldFalse.comp hm₃
  have hV : Measurable T.V := by
    unfold V fieldV fieldW
    have hA := T.measA
    have hD := T.measD
    fun_prop
  have hv := hV.comp hm₂
  have hN : Measurable (fun p : Ω × (Ω × Ω) => 1-(T.U p.1*T.U p.2.2)*T.V p.2.1) :=
    measurable_const.sub ((h₁.mul h₃).mul hv)
  have hi : Measurable (fun p : Ω × (Ω × Ω) => (T.U p.2.1+T.U p.1*T.U p.2.2*T.C p.2.1)/
          (1-(T.U p.1*T.U p.2.2)*T.V p.2.1)) :=
    (h₂.add ((h₁.mul h₃).mul hC)).div hN
  unfold pointwiseResponse northWitnessEval
  exact (((hS.mul (h₃.add hF)).div hN).mul
    (Measurable.tsum (fun n => measurable_const.mul (hi.pow_const n))))

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem integral_real_marked_response (G : Ω → ℝ) (hm : Measurable G)
    (hg : ∀ s, G s ∈ Set.Icc 0 (T.C s)) (d : ℝ) :
    d * (∫ p : Ω × (Ω × Ω), G p.1*T.pointwiseResponse (T.U p.1) p.2.1 p.2.2 ∂μ.prod (μ.prod μ)) =
      ∫ x,G x*T.response μ d (T.U x) ∂μ := by
  let f := fun p : Ω × (Ω × Ω) => G p.1*T.pointwiseResponse (T.U p.1) p.2.1 p.2.2
  have hfm : Measurable f := (hm.comp measurable_fst).mul T.meas_pointwiseResponse
  have hi : Integrable f (μ.prod (μ.prod μ)) :=
    integrable_unit_variable _ hfm (fun p => T.markedResponse_unit G hg p.1 p.2.1 p.2.2)
  have hii (x : Ω) : Integrable (fun p : Ω × Ω => f (x,p)) (μ.prod μ) :=
    integrable_unit_variable _ (hfm.comp (measurable_const.prodMk measurable_id))
      (fun p => T.markedResponse_unit G hg x p.1 p.2)
  calc
    _ = d*(∫ x, ∫ p : Ω × Ω, f (x,p) ∂μ.prod μ ∂μ) := by rw [integral_prod f hi]
    _ = d*(∫ x, ∫ s, ∫ z, f (x,s,z) ∂μ ∂μ ∂μ) := by
      congr 1
      exact integral_congr_ae (Eventually.of_forall (fun x => integral_prod _ (hii x)))
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        simp only [f,integral_const_mul,response]
        ring)

end NorthRoundState
#print axioms NorthRoundState.meas_pointwiseResponse
#print axioms NorthRoundState.integral_real_marked_response
end Response.SATModel.EnergyBridge
