module

public import SATEnergyActualSoftMass
@[expose] public section

/-!
# Actual branch clock records satisfy the exact vacancy and tail assumptions

A null exceptional set of bare records is filled by a harmless hard-true
record. On the physical experiment the records are precisely the genuine
isolated readouts. Summing across clock statuses charges one soft mass.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

section Finite
variable {A : Type} [MeasurableSpace A] [DiscreteMeasurableSpace A] [Fintype A]

def finiteMeasureLaw (μ : Measure A) [IsProbabilityMeasure μ] : Probe.Law A where
  w a := (μ {a}).toReal
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)]
    have he : (∑ a : A,μ {a}) = μ Set.univ := by
      have h := measure_biUnion_finset (μ := μ) (s := (Finset.univ : Finset A))
        (f := fun a => ({a} : Set A)) (fun _ _ _ _ hij => Set.disjoint_singleton.mpr hij)
        (fun _ _ => measurableSet_singleton _)
      simp only [Finset.mem_univ,Set.iUnion_true] at h
      rw [show (⋃ a : A,({a} : Set A)) = Set.univ by ext a; simp] at h
      exact h.symm
    rw [he,measure_univ,ENNReal.toReal_one]

theorem finiteMeasureLaw_exact (μ : Measure A) [IsProbabilityMeasure μ] :
    probeMeasure (finiteMeasureLaw μ) = μ := by
  apply Measure.ext_of_singleton
  intro a
  simp [probeMeasure_apply,Probe.avg,finiteMeasureLaw,ENNReal.ofReal_toReal,measure_ne_top]
end Finite

def branchRawClock (δ : UnitInterval) (i : Fin 3) (L : ℕ) (p : WholeHalf) : BranchClock (Fin L) :=
  finiteMeasureLaw ((rawCavityClockKernel δ i L) p)

theorem branchRawClock_measurable (δ : UnitInterval) (i : Fin 3) (L : ℕ) (a : ClockStatus (Fin L)) :
    Measurable (fun p => (branchRawClock δ i L p).w a) :=
  (rawCavityClockKernel δ i L).measurable_coe (measurableSet_singleton _)|>.ennreal_toReal

theorem isolatedStatus_isSoft (i : Fin 3) (L : ℕ) (x : HalfClockWorld) :
    (∃ t : Option (Fin L),isolatedStatus i L x = .inr t) ↔ isolatedHard i x = none := by
  unfold isolatedStatus
  cases he : isolatedHard i x
  · split_ifs <;> simp
  · simp

def softStatusSet (L : ℕ) : Set (ClockStatus (Fin L)) := {b | ∃ t,b = .inr t}

theorem rawCavityClock_soft_total (δ : UnitInterval) (i : Fin 3) (L : ℕ) (p : WholeHalf) :
    (rawCavityClockKernel δ i L) p (softStatusSet L) = halfFullKernel p (halfSoftEvent i) := by
  let f := isolatedStatus i L ∘ buildIsolatedHalf
  have hm : Measurable f := (isolatedStatus_measurable i L).comp buildIsolatedHalf_measurable
  have he : f ⁻¹' softStatusSet L = halfSoftEvent i ×ˢ (Set.univ : Set HalfClockLabels) := by
    ext x
    change (∃ t : Option (Fin L),isolatedStatus i L (buildIsolatedHalf x) = .inr t) ↔
      isolatedHardRead i x.1 = none ∧ x.2 ∈ (Set.univ : Set HalfClockLabels)
    rw [isolatedStatus_isSoft,isolatedHard_matches]
    simp
  change ((halfFullKernel.prod (Kernel.const WholeHalf (isolatedLabelLaw δ))).map f) p (softStatusSet L) = _
  rw [Kernel.map_apply _ hm,Measure.map_apply hm (DiscreteMeasurableSpace.forall_measurableSet _),he,
    Kernel.prod_apply,Kernel.const_apply,Measure.prod_prod,measure_univ,mul_one]

theorem rawBranch_soft_real (δ : UnitInterval) (i : Fin 3) (L : ℕ) (p : WholeHalf) :
    branchSoft (branchRawClock δ i L p) = (halfFullKernel p (halfSoftEvent i)).toReal := by
  rw [← rawCavityClock_soft_total δ i L]
  have he : softStatusSet L = ⋃ t : Option (Fin L),({Sum.inr t} : Set (ClockStatus (Fin L))) := by
    ext b
    simp [softStatusSet,eq_comm]
  let μ := (rawCavityClockKernel δ i L) p
  have h := measure_biUnion_finset (μ := μ) (s := (Finset.univ : Finset (Option (Fin L))))
    (f := fun t => ({Sum.inr t} : Set (ClockStatus (Fin L))))
    (fun a _ b _ hab => Set.disjoint_singleton.mpr (fun hh => hab (Sum.inr.inj hh)))
    (fun _ _ => measurableSet_singleton _)
  have he' := h
  simp only [Finset.mem_univ,Set.iUnion_true] at he'
  change (∑ a : Option (Fin L),(μ {Sum.inr a}).toReal) = (μ (softStatusSet L)).toReal
  rw [he,← ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)]
  congr 1
  simpa using he'.symm

def actualMeasuredClock (δ : UnitInterval) (i : Fin 3) (L : ℕ) : MeasuredClock WholeHalf (Fin L) where
  record p := if branchFault (branchRawClock δ i L p)<1 then branchRawClock δ i L p
    else atom (.inl true)
  measWeight b := by
    have he : (fun p : WholeHalf => (if branchFault (branchRawClock δ i L p)<1 then
        branchRawClock δ i L p else atom (.inl true)).w b) =
        (fun p => if branchFault (branchRawClock δ i L p)<1 then (branchRawClock δ i L p).w b
          else (atom (.inl true) : BranchClock (Fin L)).w b) := by
      funext p
      split_ifs <;> rfl
    rw [he]
    exact Measurable.ite
      (measurableSet_lt (branchRawClock_measurable δ i L (.inl false)) measurable_const)
      (branchRawClock_measurable δ i L b) measurable_const
  belowOne p := by
    by_cases hp : branchFault (branchRawClock δ i L p)<1
    · rwa [ite_eq_left hp]
    · rw [ite_eq_right hp]
      norm_num [branchFault,atom]

theorem actualMeasuredClock_ae (δ : UnitInterval) (i : Fin 3) (L : ℕ) :
    ∀ᵐ p ∂wholeBareLaw,(actualMeasuredClock δ i L).record p = branchRawClock δ i L p := by
  filter_upwards [rawCavityClock_fault δ i L,wholeBare_every_address_interior] with p hp hi
  have hx : branchFault (branchRawClock δ i L p)<1 := by
    change (((rawCavityClockKernel δ i L) p) {Sum.inl false}).toReal < 1
    rw [hp,ENNReal.toReal_ofReal (p 0).property.1]
    exact hi []
  simp [actualMeasuredClock,hx]

theorem actualMeasuredClock_tail (δ : UnitInterval) (i : Fin 3) (L : ℕ) (p : WholeHalf) :
    (actualMeasuredClock δ i L).softAt none p ≤
      (1-δ.val)^L * branchSoft ((actualMeasuredClock δ i L).record p) := by
  by_cases h : branchFault (branchRawClock δ i L p)<1
  · simp only [MeasuredClock.softAt,actualMeasuredClock,h,ite_true]
    rw [rawBranch_soft_real]
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (rawCavityClock_never_bound δ i L p)
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (sub_nonneg.mpr δ.property.2),
      mul_comm] at hle
    exact hle
  · simp [MeasuredClock.softAt,actualMeasuredClock,h,branchSoft,atom]

#print axioms finiteMeasureLaw_exact
#print axioms rawCavityClock_soft_total
#print axioms actualMeasuredClock_tail
end Response.SATModel.EnergyBridge
