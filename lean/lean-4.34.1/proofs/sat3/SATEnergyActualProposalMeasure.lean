module

public import SATEnergyActualIsolatedClock
public import Mathlib.Probability.ProductMeasure
@[expose] public section

/-!
# Genuine independent site labels on the actual countable scene

A proposal is one categorical label with masses δ/2, δ/2, 1−δ.
Tie coins and fallback bits are independent. The labels are sampled
once on the physical variable names and retained by every history
read. The no-proposal factor uses precisely the real time coordinates.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Finset Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge

def actualProposalLaw (δ : UnitInterval) : Probe.Law (Option Bool) where
  w o := if o = none then 1-δ.val else δ.val/2
  nonneg o := by split <;> linarith [δ.property.1,δ.property.2]
  total := by rw [Fintype.sum_option,Fintype.sum_bool]; simp

def fairBitLaw : Probe.Law Bool := booleanProbe (1/2) (by norm_num)

def roundLabelLaw (δ : UnitInterval) : Probe.Law (Option Bool × Bool) :=
  joint (actualProposalLaw δ) (fun _ => fairBitLaw)

instance : DiscreteMeasurableSpace (Option Bool × Bool) :=
  ⟨fun s => (Set.to_countable s).measurableSet⟩

instance : DiscreteMeasurableSpace Bool :=
  ⟨fun s => (Set.to_countable s).measurableSet⟩

def temporalSiteLabels (δ : UnitInterval) : Measure (ℕ → Option Bool × Bool) :=
  Measure.infinitePi (fun _ : ℕ => probeMeasure (roundLabelLaw δ))

instance (δ : UnitInterval) : IsProbabilityMeasure (temporalSiteLabels δ) := by
  unfold temporalSiteLabels
  infer_instance

def siteRowArray (δ : UnitInterval) : Measure (PhysicalRootVariable → ℕ → Option Bool × Bool) :=
  Measure.infinitePi (fun _ : PhysicalRootVariable => temporalSiteLabels δ)

def fallbackArray : Measure (PhysicalRootVariable → Bool) :=
  Measure.infinitePi (fun _ : PhysicalRootVariable => probeMeasure fairBitLaw)

def actualClockLabelLaw (δ : UnitInterval) : Measure ClockSiteLabels :=
  (siteRowArray δ).prod fallbackArray

instance (δ : UnitInterval) : IsProbabilityMeasure (actualClockLabelLaw δ) := by
  unfold actualClockLabelLaw siteRowArray fallbackArray
  infer_instance

instance : IsProbabilityMeasure rootedClauseWarningLaw := by
  unfold rootedClauseWarningLaw
  infer_instance

def actualRootClockLaw (δ : UnitInterval) : Measure RootClockWorld :=
  rootedClauseWarningLaw.prod (actualClockLabelLaw δ)

instance (δ : UnitInterval) : IsProbabilityMeasure (actualRootClockLaw δ) := by
  unfold actualRootClockLaw
  infer_instance

theorem actualClockLabel_site (δ : UnitInterval) (v : PhysicalRootVariable) :
    Measure.map (fun z : ClockSiteLabels => z.1 v) (actualClockLabelLaw δ) = temporalSiteLabels δ := by
  have hv : Measurable (fun f : PhysicalRootVariable → ℕ → Option Bool × Bool => f v) :=
    measurable_pi_apply v
  change Measure.map ((fun f : PhysicalRootVariable → ℕ → Option Bool × Bool => f v) ∘ Prod.fst)
    (actualClockLabelLaw δ) = _
  rw [← Measure.map_map hv measurable_fst]
  have hf : IsProbabilityMeasure fallbackArray := by unfold fallbackArray; infer_instance
  let _ : IsProbabilityMeasure fallbackArray := hf
  change (Measure.map (fun f : PhysicalRootVariable → ℕ → Option Bool × Bool => f v)
    ((siteRowArray δ).prod fallbackArray).fst) = _
  rw [Measure.fst_prod]
  simp only [siteRowArray,Measure.infinitePi_map_eval]

theorem actualClockLabel_round (δ : UnitInterval) (v : PhysicalRootVariable) (t : ℕ) :
    Measure.map (fun z : ClockSiteLabels => z.1 v t) (actualClockLabelLaw δ) =
      probeMeasure (roundLabelLaw δ) := by
  let f := fun z : ClockSiteLabels => z.1 v
  change Measure.map ((fun x : ℕ → Option Bool × Bool => x t) ∘ f) (actualClockLabelLaw δ) = _
  rw [← Measure.map_map (measurable_pi_apply t) ((measurable_pi_apply v).comp measurable_fst),
    actualClockLabel_site]
  exact Measure.infinitePi_map_eval _ _

theorem label_single_no_proposal (δ : UnitInterval) :
    probeMeasure (roundLabelLaw δ) (Prod.fst ⁻¹' {none}) = ENNReal.ofReal (1-δ.val) := by
  rw [probeMeasure_apply]
  have h : Probe.avg (roundLabelLaw δ) (fun a => if a ∈ Prod.fst ⁻¹' {none} then 1 else 0) =
      1-δ.val := by
    unfold roundLabelLaw
    rw [avg_joint]
    simp [actualProposalLaw,Probe.avg]
    have htotal := fairBitLaw.total
    rw [Fintype.sum_bool] at htotal
    rw [htotal,mul_one]
  rw [h]

theorem physicalLabels_no_proposals (δ : UnitInterval) (v : PhysicalRootVariable) (L : ℕ) :
    actualClockLabelLaw δ {z | ∀ t<L,(z.1 v t).1=none} = (ENNReal.ofReal (1-δ.val))^L := by
  let event : Set (Option Bool × Bool) := Prod.fst ⁻¹' {none}
  have hs : MeasurableSet event := (measurableSet_singleton _).preimage measurable_fst
  have ht : MeasurableSet (Set.pi (range L : Set ℕ) (fun _ => event)) :=
    MeasurableSet.pi (range L).countable_toSet (fun _ _ => hs)
  have he : {z : ClockSiteLabels | ∀ t<L,(z.1 v t).1=none} =
    (fun z : ClockSiteLabels => z.1 v) ⁻¹' (Set.pi (range L : Set ℕ) (fun _ => event)) := by
    ext z
    simp [event,Set.pi]
  have hmap : Measurable (fun z : ClockSiteLabels => z.1 v) :=
    (measurable_pi_apply v).comp measurable_fst
  rw [he,← Measure.map_apply hmap ht,actualClockLabel_site]
  unfold temporalSiteLabels
  rw [Measure.infinitePi_pi (μ := fun _ : ℕ => probeMeasure (roundLabelLaw δ))
    (s := range L) (t := fun _ => event) (fun _ _ => hs),show probeMeasure (roundLabelLaw δ) event =
    ENNReal.ofReal (1-δ.val) from label_single_no_proposal δ]
  simp

#print axioms actualClockLabel_round
#print axioms physicalLabels_no_proposals
end Response.SATModel.EnergyBridge