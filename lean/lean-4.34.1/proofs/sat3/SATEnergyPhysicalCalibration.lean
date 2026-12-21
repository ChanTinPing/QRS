module

public import SATEnergyMeasuredRelayBound
@[expose] public section

/-!
# Physical law calibrates the measured North relay

Two independent bare arms at the chosen fixed point imply the row and
outgoing field moments. The only dynamic symmetry used here is a
measure-preserving swap of the two arm signs keeping the true soft mass
unchanged; it never swaps or resamples the recorded past.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge
open MeasureTheory Response.ER Response.SATModel Response.SATSign.Schur
namespace NorthRoundState

variable {Ω : Type*} [MeasurableSpace Ω] (T : NorthRoundState Ω)
    (μ : Measure Ω)

def twoBare (s : Ω) : Response.SAT.Input :=
  (⟨T.A s, (T.armA s).1.le,(T.armA s).2⟩,⟨T.D s, (T.armD s).1.le,(T.armD s).2⟩)

theorem measTwoBare : Measurable T.twoBare := T.measA.subtype_mk.prodMk T.measD.subtype_mk

abbrev barePrior : Law := Response.SAT.armPrior Boundary.rate avPrior

theorem mean_bareRow
    (hb : Measure.map T.twoBare μ = Response.SAT.independent barePrior barePrior) (n : ℕ) :
    (∫ s,T.row n s ∂μ) = northCavityRow n := by
  let f := fun p : Response.SAT.Input => localRelayRow p.1.val p.2.val schurWitness n
  have hf : Measurable f := by
    unfold f localRelayRow
    apply Measurable.tsum
    intro a
    have hm : Measurable (fun p : Response.SAT.Input => waitMass p.1.val n a) := by
      unfold waitMass binMass
      fun_prop
    have hw : Measurable (fun p : Response.SAT.Input => localArmWeight p.2.val schurWitness a) := by
      unfold localArmWeight
      apply Finset.measurable_sum
      intro j _
      have hw' : Measurable (fun p : Response.SAT.Input => waitMass p.2.val j a) := by
        unfold waitMass binMass
        fun_prop
      exact hw'.mul measurable_const
    exact hm.mul hw
  have hpos := Response.SATSign.positive_arm Boundary.regular Boundary.rate
  have hal : ∀ᵐ p ∂(barePrior.toMeasure.prod barePrior.toMeasure), 0 < p.1.val :=
    Measure.quasiMeasurePreserving_fst.ae hpos
  have hdl : ∀ᵐ p ∂(barePrior.toMeasure.prod barePrior.toMeasure), 0 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae hpos
  have hi : Integrable f (barePrior.toMeasure.prod barePrior.toMeasure) := by
    refine (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable ?_
    filter_upwards [hal,hdl] with p hp hq
    have h := localRelayRow_unit ⟨hp,p.1.property.2⟩ ⟨hq,p.2.property.2⟩
      schurWitness schurWitness_unit n
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  calc
    _ = ∫ p,f p ∂Measure.map T.twoBare μ := (integral_map T.measTwoBare.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ p,f p ∂barePrior.toMeasure.prod barePrior.toMeasure := by rw [hb]; rfl
    _ = ∫ a : UnitInterval, (∫ d : UnitInterval,
      localRelayRow a.val d.val schurWitness n ∂barePrior.toMeasure) ∂barePrior.toMeasure :=
      integral_prod f hi
    _ = _ := selected_physical_mean_relay_row n

theorem mean_stationary_U
    (hb : Measure.map T.twoBare μ = Response.SAT.independent barePrior barePrior) (n : ℕ) :
    (∫ s,(T.U s)^n ∂μ) = moment avPrior n := by
  let f := fun p : Response.SAT.Input => (Response.SAT.report p.1 p.2).val ^ n
  have hf : Measurable f :=
    (show Measurable (fun p : Response.SAT.Input => (Response.SAT.report p.1 p.2).val) from
      measurable_subtypeVal.comp Response.SAT.report_meas).pow_const _
  calc
    _ = ∫ p,f p ∂Measure.map T.twoBare μ := (integral_map T.measTwoBare.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ p,f p ∂Response.SAT.independent barePrior barePrior := by rw [hb]
    _ = moment (Response.SAT.scalar Boundary.rate avPrior) n :=
      (integral_map Response.SAT.report_meas.aemeasurable (measurable_subtypeVal.pow_const n).aestronglyMeasurable).symm
    _ = _ := by rw [show Response.SAT.scalar Boundary.rate avPrior = avPrior from Boundary.stationary]

theorem mean_same_soft_flip {σ : Ω ≃ᵐ Ω} (hσ : MeasurePreserving σ μ μ)
    (hA : ∀ s, T.A (σ s) = T.D s) (hD : ∀ s, T.D (σ s) = T.A s)
    (hS : ∀ s, T.soft (σ s) = T.soft s) (n : ℕ) :
    (∫ s,(T.C s-T.soft s)*(T.V s)^n ∂μ) = ∫ s,(T.C s-T.soft s)*(T.U s)^n ∂μ := by
  have hC (s : Ω) : T.C (σ s) = T.C s := by
    unfold C fieldC fieldW
    rw [hA,hD]
    congr 1 <;> ring
  have hUV (s : Ω) : T.U (σ s) = T.V s := by
    unfold U V fieldU fieldV fieldW
    rw [hA,hD]
    congr 1
    ring
  have he (s : Ω) : (T.C s-T.soft s)*(T.V s)^n =
      (T.C (σ s)-T.soft (σ s))*(T.U (σ s))^n := by rw [hC,hS,hUV]
  simp_rw [he]
  exact hσ.integral_comp' (fun s => (T.C s-T.soft s)*(T.U s)^n)

theorem calibrated_of_physical_law
    (hb : Measure.map T.twoBare μ = Response.SAT.independent barePrior barePrior)
    {σ : Ω ≃ᵐ Ω} (hσ : MeasurePreserving σ μ μ)
    (hA : ∀ s, T.A (σ s) = T.D s) (hD : ∀ s, T.D (σ s) = T.A s)
    (hS : ∀ s, T.soft (σ s) = T.soft s) : T.Calibrated μ :=
  ⟨T.mean_bareRow μ hb,T.mean_stationary_U μ hb,T.mean_same_soft_flip μ hσ hA hD hS⟩

end NorthRoundState
#print axioms NorthRoundState.mean_bareRow
#print axioms NorthRoundState.mean_stationary_U
#print axioms NorthRoundState.mean_same_soft_flip
#print axioms NorthRoundState.calibrated_of_physical_law
end Response.SATModel.EnergyBridge
