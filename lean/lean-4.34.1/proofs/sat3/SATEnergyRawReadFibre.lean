module

public import SATEnergyBareShapeRead
@[expose] public section

/-! For an observed count and ordered list of child records, keep the
exact Poisson degree coefficient and the product of the genuine child
restricted measures. No normalization on a possibly null fibre. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Set Finset Response.ER
namespace Response.SATModel.EnergyBridge

def reportFibre {X Y : Type} (f : X → Y) (r : Y) : Set X := f ⁻¹' {r}

theorem reportFibre_measurable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {f : X → Y} (hf : Measurable f) (r : Y) :
    MeasurableSet (reportFibre f r) :=
  hf (measurableSet_singleton r)

theorem rawRead_arity_preimage {X Y : Type} (f : X → Y) (s : CountedReport Y) (k : ℕ) :
    (Sigma.mk (β:=fun n : ℕ => Fin n → X) k) ⁻¹' reportFibre (rawRead f) s =
      if h : k=s.1 then Set.univ.pi (fun i : Fin k => reportFibre f (s.2 (Fin.cast h i))) else ∅ := by
  classical
  by_cases h : k=s.1
  · obtain ⟨m,t⟩ := s
    change k=m at h
    subst m
    ext x
    simp [reportFibre,rawRead,funext_iff]
  · rw [dite_eq_right h]
    ext x
    simp only [reportFibre,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false]
    apply iff_false_intro
    intro e
    have he : (rawRead f (⟨k,x⟩ : CountedReport X)).1 = s.1 :=
      congrArg (fun z : CountedReport Y => z.1) e
    exact h he

theorem arityLayer_restrict_rawRead {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : ProbabilityMeasure X) {f : X → Y} (hf : Measurable f)
    (s : CountedReport Y) (k : ℕ) :
    (arityLayer μ k).toMeasure.restrict (reportFibre (rawRead f) s) =
      if k=s.1 then
        Measure.map (Sigma.mk (β:=fun n : ℕ => Fin n → X) s.1)
          (Measure.pi (fun i : Fin s.1 => μ.toMeasure.restrict (reportFibre f (s.2 i))))
        else 0 := by
  let _ : MeasurableSingletonClass (CountedReport Y) := countedReport_singleton
  change (Measure.map (Sigma.mk k) (piReport μ.toMeasure k)).restrict
    (reportFibre (rawRead f) s)=_
  rw [Measure.restrict_map (measurable_sigma_mk_of k) (reportFibre_measurable (rawRead_meas hf) s),
    rawRead_arity_preimage]
  by_cases h : k=s.1
  · obtain ⟨m,t⟩ := s
    change k=m at h
    subst m
    simp [piReport,Measure.restrict_pi_pi]
  · rw [dite_eq_right h,ite_eq_right h,Measure.restrict_empty,Measure.map_zero]

theorem countedPoisson_restrict_rawRead {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (d : ℝ) (μ : ProbabilityMeasure X) {f : X → Y}
    (hf : Measurable f) (s : CountedReport Y) :
    (countedPoisson d μ).toMeasure.restrict (reportFibre (rawRead f) s) =
      ENNReal.ofReal (poissonMass (max d 0) s.1) •
        Measure.map (Sigma.mk (β:=fun n : ℕ => Fin n → X) s.1)
          (Measure.pi (fun i : Fin s.1 => μ.toMeasure.restrict (reportFibre f (s.2 i)))) := by
  let _ : MeasurableSingletonClass (CountedReport Y) := countedReport_singleton
  let A := fun k => ENNReal.ofReal (poissonMass (max d 0) k) • (arityLayer μ k).toMeasure
  change (Measure.sum A).restrict (reportFibre (rawRead f) s)=_
  rw [Measure.restrict_sum A (reportFibre_measurable (rawRead_meas hf) s)]
  simp_rw [A,Measure.restrict_smul,arityLayer_restrict_rawRead μ hf s]
  ext t ht
  rw [Measure.sum_apply _ ht,tsum_eq_single s.1]
  · simp
  · intro n hn
    simp [hn]

#print axioms arityLayer_restrict_rawRead
#print axioms countedPoisson_restrict_rawRead
end Response.SATModel.EnergyBridge
