module

public import SATEnergyWholeBareLaw
public import SATEnergyProjectiveUniqueness
@[expose] public section

/-!
# The whole bare variable half has independent Poisson child halves

Generate the two labelled lists directly under their Poisson product
law on *whole* variable halves, then report the compatible complete
window sequence. Uniqueness identifies this law, not just any finite
list of its marginals, with the preceding whole bare law.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Response.SATModel
namespace Response.SATModel.EnergyBridge

private theorem ae_all_counted {X : Type} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (d : ℝ) {P : X → Prop}
    (hP : MeasurableSet {x | P x}) (h : ∀ᵐ x ∂μ.toMeasure,P x) :
    ∀ᵐ p ∂(countedPoisson d μ).toMeasure,∀ i : Fin p.1,P (p.2 i) := by
  change ∀ᵐ p ∂Measure.sum (fun k => ENNReal.ofReal (Response.ER.poissonMass (max d 0) k) •
      (arityLayer μ k).toMeasure),∀ i : Fin p.1,P (p.2 i)
  apply Measure.ae_sum_iff.mpr
  intro k
  apply Measure.ae_smul_measure _ _
  have hs : MeasurableSet {p : CountedReport X | ∀ i : Fin p.1,P (p.2 i)} := by
    have hm : Measurable (fun p : CountedReport X => ∀ i : Fin p.1,P (p.2 i)) :=
      measurable_of_sigma_components (fun k => Measurable.forall (fun i =>
        measurableSet_setOfPred.mp (hP.preimage (measurable_pi_apply i))))
    exact hm.setOf
  change ∀ᵐ p ∂Measure.map (Sigma.mk (β := fun n : ℕ => Fin n → X) k) (piReport μ.toMeasure k),∀ i : Fin p.1,P (p.2 i)
  apply (ae_map_iff (measurable_sigma_mk_of k).aemeasurable hs).mpr
  exact eventually_all.mpr (fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually h)

abbrev WholeHalf := (n : ℕ) → FieldWindow n
abbrev WholeClauseHalf := WholeHalf × WholeHalf
abbrev WholeStar := CountedReport WholeClauseHalf × CountedReport WholeClauseHalf

def wholeChildPrior : ProbabilityMeasure WholeClauseHalf :=
  ⟨wholeBareLaw.prod wholeBareLaw,inferInstance⟩

def wholeStarArm : ProbabilityMeasure (CountedReport WholeClauseHalf) :=
  countedPoisson Boundary.rate wholeChildPrior

def wholeStarLaw : Measure WholeStar := wholeStarArm.toMeasure.prod wholeStarArm.toMeasure

instance : IsProbabilityMeasure wholeStarLaw := by
  unfold wholeStarLaw
  infer_instance

def wholeReadLevel (n : ℕ) (p : WholeStar) : FieldWindow (n+1) :=
  let read := rawRead (Prod.map (fun c : WholeHalf => c n) (fun c : WholeHalf => c n))
  (read p.1,read p.2)

def gatherStar (p : WholeStar) : WholeHalf
  | 0 => windowField 1 (wholeReadLevel 0 p)
  | n+1 => wholeReadLevel n p

theorem wholeReadLevel_measurable (n : ℕ) : Measurable (wholeReadLevel n) := by
  let f : WholeClauseHalf → FieldWindow n × FieldWindow n :=
    Prod.map (fun c : WholeHalf => c n) (fun c : WholeHalf => c n)
  have hm : Measurable f := (measurable_pi_apply n).prodMap (measurable_pi_apply n)
  exact (rawRead_meas hm).prodMap (rawRead_meas hm)

theorem gatherStar_measurable : Measurable gatherStar := by
  apply Measurable.of_eval
  rintro (_|n)
  · exact (windowField_meas 1).comp (wholeReadLevel_measurable 0)
  · exact wholeReadLevel_measurable n

theorem wholeStar_readLevel (n : ℕ) :
    Measure.map (wholeReadLevel n) wholeStarLaw = windowMeasure (n+1) := by
  let f : WholeClauseHalf → FieldWindow n × FieldWindow n :=
    Prod.map (fun c : WholeHalf => c n) (fun c : WholeHalf => c n)
  have hm : Measurable f := (measurable_pi_apply n).prodMap (measurable_pi_apply n)
  let target : ProbabilityMeasure (FieldWindow n × FieldWindow n) :=
    ⟨(windowMeasure n).prod (windowMeasure n),inferInstance⟩
  have hp : ProbabilityMeasure.map wholeChildPrior f = target := by
    apply Subtype.ext
    change Measure.map f (wholeBareLaw.prod wholeBareLaw) = (windowMeasure n).prod (windowMeasure n)
    unfold f
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply n) (measurable_pi_apply n),wholeBareLaw_window]
  have ha : Measure.map (rawRead f) wholeStarArm.toMeasure =
      (countedPoisson Boundary.rate target).toMeasure :=
    (countedPoisson_map Boundary.rate wholeChildPrior hm).trans (by rw [hp])
  let _ : MeasurableSpace (CountedReport (FieldWindow n × FieldWindow n) ×
      CountedReport (FieldWindow n × FieldWindow n)) := fieldWindowSpace (n+1)
  change Measure.map (Prod.map (rawRead f) (rawRead f))
    (wholeStarArm.toMeasure.prod wholeStarArm.toMeasure) = _
  rw [← Measure.map_prod_map _ _ (rawRead_meas hm) (rawRead_meas hm),ha]
  rfl

def windowCoherent (c : WholeHalf) : Prop := ∀ n,c n = coarseWindow n (c (n+1))

theorem windowCoherent_measurable : MeasurableSet {c | windowCoherent c} := by
  rw [measurableSet_setOfPred]
  apply Measurable.forall
  intro n
  rw [← measurableSet_setOfPred]
  exact measurableSet_eq_fun (measurable_pi_apply n)
    (show Measurable (fun c : WholeHalf => coarseWindow n (c (n+1))) from
      (coarseWindow_meas n).comp (measurable_pi_apply (n+1)))

theorem wholeStar_ae_each_child {P : WholeHalf → Prop}
    (hP : MeasurableSet {p | P p}) (h : ∀ᵐ p ∂wholeBareLaw,P p) :
    ∀ᵐ p ∂wholeStarLaw,
    (∀ i : Fin p.1.1,P (p.1.2 i).1 ∧ P (p.1.2 i).2) ∧
    (∀ i : Fin p.2.1,P (p.2.2 i).1 ∧ P (p.2.2 i).2) := by
  have hc : ∀ᵐ p ∂wholeChildPrior.toMeasure,P p.1 ∧ P p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  have hcm : MeasurableSet {p : WholeClauseHalf | P p.1 ∧ P p.2} :=
    (hP.preimage measurable_fst).inter (hP.preimage measurable_snd)
  have ha := ae_all_counted wholeChildPrior Boundary.rate hcm hc
  exact (Measure.quasiMeasurePreserving_fst.ae ha).and (Measure.quasiMeasurePreserving_snd.ae ha)

theorem wholeStar_children_coherent :
    ∀ᵐ p ∂wholeStarLaw,
    (∀ i : Fin p.1.1,windowCoherent (p.1.2 i).1 ∧ windowCoherent (p.1.2 i).2) ∧
    (∀ i : Fin p.2.1,windowCoherent (p.2.2 i).1 ∧ windowCoherent (p.2.2 i).2) := by
  have hc : ∀ᵐ p ∂wholeChildPrior.toMeasure,windowCoherent p.1 ∧ windowCoherent p.2 := by
    exact (Measure.quasiMeasurePreserving_fst.ae wholeBareLaw_coherent).and
      (Measure.quasiMeasurePreserving_snd.ae wholeBareLaw_coherent)
  have hcm : MeasurableSet {p : WholeClauseHalf | windowCoherent p.1 ∧ windowCoherent p.2} :=
    (windowCoherent_measurable.preimage measurable_fst).inter (windowCoherent_measurable.preimage measurable_snd)
  have ha := ae_all_counted wholeChildPrior Boundary.rate hcm hc
  exact (Measure.quasiMeasurePreserving_fst.ae ha).and (Measure.quasiMeasurePreserving_snd.ae ha)

theorem gatherStar_coherent :
    ∀ᵐ p ∂wholeStarLaw,windowCoherent (gatherStar p) := by
  filter_upwards [wholeStar_children_coherent] with p hp
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    rcases hp with ⟨hl,hr⟩
    change wholeReadLevel n p = coarseWindow (n+1) (wholeReadLevel (n+1) p)
    unfold wholeReadLevel
    change
      ((⟨p.1.1,fun i => ((p.1.2 i).1 n, (p.1.2 i).2 n)⟩ :
        CountedReport (FieldWindow n × FieldWindow n)),
      (⟨p.2.1,fun i => ((p.2.2 i).1 n, (p.2.2 i).2 n)⟩ :
        CountedReport (FieldWindow n × FieldWindow n))) =
      (⟨p.1.1,fun i => (coarseWindow n ((p.1.2 i).1 (n+1)),
        coarseWindow n ((p.1.2 i).2 (n+1)))⟩,
      ⟨p.2.1,fun i => (coarseWindow n ((p.2.2 i).1 (n+1)),
        coarseWindow n ((p.2.2 i).2 (n+1)))⟩)
    exact congrArg₂ Prod.mk (congrArg (Sigma.mk p.1.1) (funext (fun i =>
      Prod.ext ((hl i).1 n) ((hl i).2 n)))) (congrArg (Sigma.mk p.2.1) (funext (fun i =>
      Prod.ext ((hr i).1 n) ((hr i).2 n))))

theorem wholeStar_builds_bareLaw :
    Measure.map gatherStar wholeStarLaw = wholeBareLaw := by
  have hP : ∀ᵐ p ∂Measure.map gatherStar wholeStarLaw,windowCoherent p :=
    (ae_map_iff gatherStar_measurable.aemeasurable windowCoherent_measurable).mpr gatherStar_coherent
  apply coherentLaws_unique coarseWindow coarseWindow_meas _ _ hP wholeBareLaw_coherent
  rintro (_|n)
  · rw [wholeBareLaw_window,Measure.map_map (measurable_pi_apply 0) gatherStar_measurable]
    change Measure.map (windowField 1 ∘ wholeReadLevel 0) wholeStarLaw = windowMeasure 0
    rw [← Measure.map_map (windowField_meas 1) (wholeReadLevel_measurable 0),wholeStar_readLevel]
    exact bareWindowLaw_projective 0
  · rw [wholeBareLaw_window,Measure.map_map (measurable_pi_apply (n+1)) gatherStar_measurable]
    exact wholeStar_readLevel n

#print axioms wholeStar_readLevel
#print axioms wholeStar_children_coherent
#print axioms gatherStar_coherent
#print axioms wholeStar_builds_bareLaw
end Response.SATModel.EnergyBridge