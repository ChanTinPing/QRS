module

public import SATEnergyActualStarClockEvent
public import SATEnergyPhysicalCalibration
@[expose] public section

/-!
# Actual continuous round-state masses consume one root vacancy budget

On the physical branch, `S` is the soft-unset mass, `q` the disjoint
soft-old-false mass, and `G` the subset of `S` with a current
false-direction request. All three read the same whole-mark kernel and
the same label array. The only totalization is on a null set of bare
environments where the conditional kernel version need not be physical.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

abbrev MarkAndLabels := MarkedPath × HalfClockLabels

def physicalRoundInput (δ : UnitInterval) : Kernel WholeHalf MarkAndLabels :=
  halfFullKernel.prod (Kernel.const WholeHalf (isolatedLabelLaw δ))

instance (δ : UnitInterval) : IsMarkovKernel (physicalRoundInput δ) := by
  unfold physicalRoundInput
  infer_instance

def inputClockWorld (i : Fin 3) (x : MarkAndLabels) : RootClockWorld :=
  isolateClockHalf i (buildIsolatedHalf x)

theorem inputClockWorld_measurable (i : Fin 3) : Measurable (inputClockWorld i) :=
  (isolateClockHalf_measurable i).comp buildIsolatedHalf_measurable

def actualVacancyEvent (i : Fin 3) (t : ℕ) : Set MarkAndLabels :=
  {x | isolatedHardRead i x.1 = none ∧ isolatedClock i t (buildIsolatedHalf x) = t}

def actualOldFalseEvent (i : Fin 3) (t : ℕ) : Set MarkAndLabels :=
  {x | isolatedHardRead i x.1 = none ∧ isolatedClock i t (buildIsolatedHalf x) < t ∧
    let w := inputClockWorld i x
    clockBit t (trueCavityReq w (actualClockHistory w t) none i) (trueTie w none i) (trueFallback w none i) = false}

def actualAskEvent (i : Fin 3) (t : ℕ) (b : Bool) : Set MarkAndLabels :=
  actualVacancyEvent i t ∩ {x | let w := inputClockWorld i x
    trueCavityReq w (actualClockHistory w (t+1)) none i t b}

theorem actualVacancyEvent_measurable (i : Fin 3) (t : ℕ) : MeasurableSet (actualVacancyEvent i t) :=
  (((isolatedHardRead_measurable i).comp measurable_fst).eq measurable_const).setOf.inter
    (((isolatedClock_measurable i t).comp buildIsolatedHalf_measurable).eq measurable_const).setOf

theorem actualOldFalseEvent_measurable (i : Fin 3) (t : ℕ) : MeasurableSet (actualOldFalseEvent i t) := by
  have hm := (clockBit_measurable (Ω:=RootClockWorld)
    (q:=fun w => trueCavityReq w (actualClockHistory w t) none i) t
    (trueCavityReq_measurable _ (actualClockHistory_measurable t) none i)
    (fun w r => trueTie w none i r) (trueTie_measurable none i)
    (fun w => trueFallback w none i) (trueFallback_measurable none i)).comp (inputClockWorld_measurable i)
  exact (((isolatedHardRead_measurable i).comp measurable_fst).eq measurable_const).setOf.inter
    ((measurableSet_lt ((isolatedClock_measurable i t).comp buildIsolatedHalf_measurable) measurable_const).inter
      (hm.eq measurable_const).setOf)

theorem actualAskEvent_measurable (i : Fin 3) (t : ℕ) (b : Bool) :
    MeasurableSet (actualAskEvent i t b) :=
  (actualVacancyEvent_measurable i t).inter
    (((trueCavityReq_measurable _ (actualClockHistory_measurable (t+1)) none i t b).comp
      (inputClockWorld_measurable i)).setOf)

def rawRootSoft (δ : UnitInterval) (i : Fin 3) (p : WholeHalf) : ℝ :=
  ((physicalRoundInput δ) p (halfSoftEvent i ×ˢ (Set.univ : Set HalfClockLabels))).toReal

def rawRootVacancy (δ : UnitInterval) (i : Fin 3) (t : ℕ) (p : WholeHalf) : ℝ :=
  ((physicalRoundInput δ) p (actualVacancyEvent i t)).toReal

def rawRootOldFalse (δ : UnitInterval) (i : Fin 3) (t : ℕ) (p : WholeHalf) : ℝ :=
  ((physicalRoundInput δ) p (actualOldFalseEvent i t)).toReal

def rawRootAsk (δ : UnitInterval) (i : Fin 3) (t : ℕ) (b : Bool) (p : WholeHalf) : ℝ :=
  ((physicalRoundInput δ) p (actualAskEvent i t b)).toReal

theorem rawRootSoft_exact (δ : UnitInterval) (i : Fin 3) :
    ∀ᵐ p ∂wholeBareLaw,rawRootSoft δ i p =
      fieldC (bareArmValue (actualArm p true)).val (bareArmValue (actualArm p false)).val := by
  filter_upwards [actualConditionalSoft_mass i,goodBare_ae] with p hp hg
  rw [rawRootSoft,physicalRoundInput,Kernel.prod_apply,Kernel.const_apply,Measure.prod_prod,
    measure_univ,mul_one,hp,ENNReal.toReal_ofReal]
  exact (fieldC_pos_of_arms
    ⟨bareArm_pos_of_interior (actualArm p true) (actualArm_interior hg.2 true),
        (bareArmValue (actualArm p true)).property.2⟩
    ⟨bareArm_pos_of_interior (actualArm p false) (actualArm_interior hg.2 false),
        (bareArmValue (actualArm p false)).property.2⟩).le

theorem rawRootVacancy_budget (δ : UnitInterval) (i : Fin 3) (t : ℕ) (p : WholeHalf) :
    rawRootVacancy δ i t p + rawRootOldFalse δ i t p ≤ rawRootSoft δ i p := by
  let μ := (physicalRoundInput δ) p
  have hdis : Disjoint (actualVacancyEvent i t) (actualOldFalseEvent i t) := by
    apply Set.disjoint_left.mpr
    intro x hs hq
    have h1 : isolatedClock i t (buildIsolatedHalf x) = t := hs.2
    have h2 : isolatedClock i t (buildIsolatedHalf x) < t := hq.2.1
    rw [h1] at h2
    exact (lt_irrefl t) h2
  have hsub : actualVacancyEvent i t ∪ actualOldFalseEvent i t ⊆
      halfSoftEvent i ×ˢ (Set.univ : Set HalfClockLabels) :=
    fun x hx => ⟨hx.elim (fun h => h.1) (fun h => h.1),Set.mem_univ _⟩
  unfold rawRootVacancy rawRootOldFalse rawRootSoft
  change (μ (actualVacancyEvent i t)).toReal + (μ (actualOldFalseEvent i t)).toReal ≤ _
  rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
    ← measure_union hdis (actualOldFalseEvent_measurable i t)]
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)

theorem rawRootAsk_le_vacancy (δ : UnitInterval) (i : Fin 3) (t : ℕ) (b : Bool) (p : WholeHalf) :
    rawRootAsk δ i t b p ≤ rawRootVacancy δ i t p :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)

#print axioms rawRootSoft_exact
#print axioms rawRootVacancy_budget
#print axioms rawRootAsk_le_vacancy
end Response.SATModel.EnergyBridge
