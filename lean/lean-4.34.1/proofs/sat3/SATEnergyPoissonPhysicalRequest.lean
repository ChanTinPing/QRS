module

public import SATEnergyPoissonStateCover
public import SATEnergyMeasuredRelayProduct
@[expose] public section

/-!
# From the real two-slot Poisson cover to the AV request estimate

A cavity state is produced by an ordinary independent Poisson list and
all extra bare data. All clauses compete inside that same list. For each
clause the two possible transmitting endpoints are included by swapping
the two actual independently generated children, not by resampling a
successful transmitter. The dynamics still supplies the pointwise
last-request cover (a property of actual BP marks / shared labels).
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge
open MeasureTheory Filter Response.SATModel
namespace NorthRoundState

variable {Ω : Type} [MeasurableSpace Ω] (T : NorthRoundState Ω)
    (G : Ω → ℝ)

def markWeight (s : Ω) (p : Ω × Ω) := G p.1*T.pointwiseResponse (T.U p.1) s p.2

def twoMarks (p : Ω × (Ω × Ω)) := T.markWeight G p.1 p.2 + T.markWeight G p.1 p.2.swap

set_option maxHeartbeats 600000 in
theorem measurable_markWeight (hm : Measurable G) :
    Measurable (fun p : Ω × (Ω × Ω) => T.markWeight G p.1 p.2) := by
  have hmap : Measurable (fun p : Ω × (Ω × Ω) => (p.2.1,(p.1,p.2.2))) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hG : Measurable (fun p : Ω × (Ω × Ω) => G p.2.1) :=
    hm.comp (measurable_fst.comp measurable_snd)
  have hR : Measurable (fun p : Ω × (Ω × Ω) => T.pointwiseResponse (T.U p.2.1) p.1 p.2.2) :=
    by simpa only [Function.comp_def] using T.meas_pointwiseResponse.comp hmap
  have he : (fun p : Ω × (Ω × Ω) => T.markWeight G p.1 p.2) =
      ((fun p : Ω × (Ω × Ω) => G p.2.1) *
        (fun p : Ω × (Ω × Ω) => T.pointwiseResponse (T.U p.2.1) p.1 p.2.2)) := by
    funext p
    simp only [markWeight, Pi.mul_apply]
  rw [he]
  exact hG.mul hR

set_option maxHeartbeats 600000 in
theorem measurable_twoMarks (hm : Measurable G) : Measurable (T.twoMarks G) := by
  have hswap : Measurable (fun p : Ω × (Ω × Ω) => (p.1,p.2.swap)) :=
    measurable_fst.prodMk (measurable_swap.comp measurable_snd)
  have h := T.measurable_markWeight G hm
  have h' : Measurable (fun p : Ω × (Ω × Ω) => T.markWeight G p.1 p.2.swap) :=
    by simpa only [Function.comp_def] using h.comp hswap
  have he : T.twoMarks G = ((fun p : Ω × (Ω × Ω) => T.markWeight G p.1 p.2) +
      (fun p : Ω × (Ω × Ω) => T.markWeight G p.1 p.2.swap)) := by
    funext p
    simp only [twoMarks, Pi.add_apply]
  rw [he]
  exact h.add h'

theorem twoMarks_range (hg : ∀ s, G s ∈ Set.Icc 0 (T.C s)) (p : Ω × (Ω × Ω)) :
    T.twoMarks G p ∈ Set.Icc 0 2 := by
  have h1 := T.markedResponse_unit G hg p.2.1 p.1 p.2.2
  have h2 := T.markedResponse_unit G hg p.2.2 p.1 p.2.1
  exact ⟨add_nonneg h1.1 h2.1, (add_le_add h1.2 h2.2).trans_eq (by norm_num)⟩

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

set_option maxHeartbeats 600000 in
theorem integrated_twoMarks (hm : Measurable G) (hg : ∀ s, G s ∈ Set.Icc 0 (T.C s)) :
    Boundary.rate*(∫ s,∫ p,T.twoMarks G (s,p) ∂μ.prod μ ∂μ) =
      ∫ x,G x*T.roundOperator μ x ∂μ := by
  have hh (s : Ω) : Integrable (T.markWeight G s) (μ.prod μ) := by
    have hp : Measurable (fun p : Ω × Ω => (s,p)) := measurable_const.prodMk measurable_id
    have hf : Measurable (T.markWeight G s) := by
      simpa only [Function.comp_def] using (T.measurable_markWeight G hm).comp hp
    exact integrable_unit_variable _ hf (fun p => T.markedResponse_unit G hg p.1 s p.2)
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
      ⟨integral_nonneg (fun z => (T.markedResponse_unit G hg p.2 p.1 z).1),
        (integral_mono (integrable_unit_variable _
          ((T.measurable_markWeight G hm).comp (measurable_const.prodMk
            (measurable_const.prodMk measurable_id)))
          (fun z => T.markedResponse_unit G hg p.2 p.1 z))
          (integrable_const 1) (fun z => (T.markedResponse_unit G hg p.2 p.1 z).2)).trans_eq (by simp)⟩)
  simp_rw [hpair,integral_const_mul,show ∀ s,(∫ p,T.markWeight G s p ∂μ.prod μ) =
    ∫ x,∫ z,f (s,(x,z)) ∂μ ∂μ from hsec]
  rw [integral_integral_swap hFI]
  rw [← mul_assoc,show Boundary.rate*2=3*avDensity by change 3*Boundary.density/2*2=3*Boundary.density; ring]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
  simp only [f,markWeight,integral_const_mul,roundOperator,response]
  ring

variable {E : Type*} [MeasurableSpace E] (η : Measure E) [IsProbabilityMeasure η]

theorem actual_AV_request_from_poisson_cover
    (hG : Measurable G) (hg : ∀ s, G s ∈ Set.Icc 0 (T.C s))
    {δ : ℝ} (hδ : 0 ≤ δ) (cal : T.Calibrated μ)
    (off : ∀ k, ((Fin k → Ω × Ω) × E) → Ω) (hOff : ∀ k, Measurable (off k))
    (hμ : (Response.SAT.poissonMix Boundary.rate (remainingLaw (μ.prod μ) η off)).toMeasure = μ)
    (cover : ∀ k (a : Fin k → Ω × Ω) e,
      T.witness (off k (a,e))*G (off k (a,e)) ≤
        (δ/2)*(T.witness (off k (a,e))*T.C (off k (a,e)))+
        conditionalListMark (fun j z => T.twoMarks G (off j (z.2,e),z.1)) k a) :
    (∫ s,G s ∂μ) ≤ δ/(2*(1-(97/100:ℝ))) := by
  have hp₀ : 0 ≤ δ/2 := div_nonneg hδ (by norm_num)
  have hP (s : Ω) : (δ/2)*(T.witness s*T.C s) ∈ Set.Icc 0 (δ/2) := by
    have h := T.witness_times_request (G := T.C) (fun y => ⟨(T.C_range y).1,le_rfl⟩) s
    exact ⟨mul_nonneg hp₀ h.1,mul_le_of_le_one_right hp₀ h.2⟩
  have he := actual_poisson_state_cover (μ.prod μ) η off hOff
    (fun s => T.witness s*G s) (fun s => (δ/2)*(T.witness s*T.C s)) (T.twoMarks G)
    (T.measWitness.mul hG) (measurable_const.mul (T.measWitness.mul T.measC)) (T.measurable_twoMarks G hG)
    (T.witness_times_request hg) hP (T.twoMarks_range G hg) Boundary.rate_pos.le cover
  dsimp only at he
  rw [hμ,integral_const_mul,T.integrated_twoMarks G μ hG hg] at he
  exact T.actual_AV_request_bound μ cal hG hg hδ he

end NorthRoundState
#print axioms NorthRoundState.integrated_twoMarks
#print axioms NorthRoundState.actual_AV_request_from_poisson_cover
end Response.SATModel.EnergyBridge
