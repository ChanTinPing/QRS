module

public import SATEnergyCavityLift
public import SATEnergyCavityReduction
@[expose] public section

/-! Cavity calibration from the *same* version of the posterior that
is used for evaluating the fee. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter ProbabilityTheory
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge ER SAT

variable {X Q : Type} [MeasurableSpace X] [MeasurableSpace Q]
  {p : X → UnitInterval} {R : X → Bool → ProbabilityMeasure Q}
  {M : Measure X} [IsProbabilityMeasure M] {ν : ChannelLaw}

theorem Lift.mapped (L : Lift M p R ν) (hp : Measurable p) (hr : ReaderMeas R) :
    ν.toMeasure = (M ⊗ₘ mixKernel hp hr).map (fun z : X × Q => (p z.1, L.post z.1 z.2)) := by
  have hu : Measurable (fun z : X × Q => (p z.1, L.post z.1 z.2)) :=
    (hp.comp measurable_fst).prodMk L.measurable
  ext T hT
  rw [L.law T hT,Measure.map_apply hu hT,Measure.compProd_apply (hu hT)]
  refine lintegral_congr fun x => ?_
  exact Measure.map_apply (hu.comp measurable_prodMk_left) hT

theorem Lift.int (L : Lift M p R ν) (hp : Measurable p) (hr : ReaderMeas R)
    (g : Input → ℝ) (hg : Continuous g) :
    ∫ z, g z ∂ν.toMeasure = ∫ x, ∫ q, g (p x, L.post x q) ∂soup (p x) (R x) ∂M := by
  let u := fun z : X × Q => (p z.1, L.post z.1 z.2)
  have hu : Measurable u := (hp.comp measurable_fst).prodMk L.measurable
  have hi : Integrable g ν.toMeasure := compact_int hg
  rw [L.mapped hp hr] at hi ⊢
  rw [integral_map hu.aemeasurable hg.aestronglyMeasurable]
  exact Measure.integral_compProd ((integrable_map_measure hg.aestronglyMeasurable
        hu.aemeasurable).mp hi)

omit [IsProbabilityMeasure M] in
theorem Lift.mean (L : Lift M p R ν) :
    ∀ᵐ x ∂M, ∫ q, (L.post x q).val ∂soup (p x) (R x) = (p x).val := by
  filter_upwards [L.bayes] with x hx
  have hm : Measurable (L.post x) := L.measurable.comp measurable_prodMk_left
  have hy := hx Set.univ MeasurableSet.univ
  rw [Measure.restrict_univ,measure_univ,mul_one] at hy
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun q => (L.post x q).property.1))
      hm.subtypeVal.aestronglyMeasurable,hy,ENNReal.toReal_ofReal (p x).property.1]

theorem Lift.cal (L : Lift M p R ν) (hp : Measurable p) (hr : ReaderMeas R)
    {ρ : ER.Law} (hm : M.map p = ρ.toMeasure) : Calibrated ρ ν := by
  intro g hg
  have hw : Continuous (fun x : UnitInterval => x.val * g x) := by fun_prop
  rw [L.int hp hr (fun z : Input => g z.1) (hg.comp continuous_fst),
    L.int hp hr _ (show Continuous (fun z : Input => z.2.val * g z.1) by fun_prop),
    ← hm,integral_map hp.aemeasurable hg.aestronglyMeasurable,
    integral_map hp.aemeasurable hw.aestronglyMeasurable]
  constructor
  · apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    let _ := soup_prob (p x) (R x)
    simp
  · apply integral_congr_ae
    filter_upwards [L.mean] with x hx
    rw [integral_mul_const,hx]

variable {d : ℕ}

theorem Arms.v_meas (K : Arms d) : ReaderMeas K.v := by
  intro b
  exact (measurable_of_countable (fun z : Bool × BareShape d =>
    (K.left z.1 z.2 b : Measure (Output d)))).comp
    (measurable_snd.prodMk ((actualShapeReport_measurable d).comp measurable_fst))

theorem Arms.c_meas (K : Arms d) : ReaderMeas K.c := by
  intro b
  exact (measurable_of_countable (fun z : BareShape d × BareShape d =>
    (K.right z b : Measure (Output d)))).comp
    ((actualShapeReport_measurable d).prodMap (actualShapeReport_measurable d))

theorem Vprior_meas : Measurable Vprior := (measurable_pi_apply 0).comp measurable_fst
theorem Cprior_meas : Measurable Cprior := by
  have hf : Measurable (fun p : WholeHalf => p 0) := measurable_pi_apply 0
  exact mult_cont.measurable.comp (hf.prodMap hf)

theorem Vprior_law : Vground.map Vprior = ρ₀.toMeasure := by
  let f := fun p : WholeHalf => p 0
  have hf : Measurable f := measurable_pi_apply 0
  change Vground.map (f ∘ Prod.fst) = _
  rw [←Measure.map_map hf measurable_fst, Vground,Measure.map_fst_prod]
  rw [measure_univ,one_smul]
  exact wholeBareLaw_readField 0

theorem Cprior_law : Cground.map Cprior = σ₀.toMeasure := by
  let f := fun p : WholeHalf => p 0
  have hf : Measurable f := measurable_pi_apply 0
  have hm : wholeBareLaw.map f = ρ₀.toMeasure := wholeBareLaw_readField 0
  change (wholeBareLaw.prod wholeBareLaw).map ((Function.uncurry mult) ∘ Prod.map f f) =
    (ρ₀.toMeasure.prod ρ₀.toMeasure).map (Function.uncurry mult)
  rw [←Measure.map_map mult_cont.measurable (hf.prodMap hf),
    ←Measure.map_prod_map _ _ hf hf,hm]

theorem Arms.lifts (K : Arms d) :
    ∃ ν κ, Nonempty (VPost K ν) ∧ Nonempty (CPost K κ) ∧
      Calibrated ρ₀ ν ∧ Calibrated σ₀ κ := by
  let _ : IsProbabilityMeasure Vground := by unfold Vground; infer_instance
  let _ : IsProbabilityMeasure Cground := by unfold Cground; infer_instance
  obtain ⟨ν,⟨v⟩⟩ := lift_exists Vground Vprior_meas K.v_meas
  obtain ⟨κ,⟨c⟩⟩ := lift_exists Cground Cprior_meas K.c_meas
  exact ⟨ν,κ,⟨v⟩,⟨c⟩,v.cal Vprior_meas K.v_meas Vprior_law,
    c.cal Cprior_meas K.c_meas Cprior_law⟩

#print axioms Arms.lifts
end Response.SATModel.ReverseReport.Cavity
