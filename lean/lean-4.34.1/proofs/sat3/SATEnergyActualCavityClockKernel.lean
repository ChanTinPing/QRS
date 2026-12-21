module

public import SATEnergyMeasuredIsolatedStatus
@[expose] public section

/-!
# Actual conditional cavity-clock law and its exact never-adopted bound

The complete half history is drawn conditional on its original bare
environment. A separate true product label array on the same physical
addresses is sampled once. The same conditional clock experiment
gives the fault field and the soft-mass bound for the never-adopted
status (without replacing advanced clocks by independent clocks).
-/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Finset
namespace Response.SATModel.EnergyBridge

def isolatedLabelLaw (δ : Response.ER.UnitInterval) : Measure HalfClockLabels :=
  (Measure.infinitePi fun _ : TapeAddress => temporalSiteLabels δ).prod
    (Measure.infinitePi fun _ : TapeAddress => probeMeasure fairBitLaw)

instance (δ : Response.ER.UnitInterval) : IsProbabilityMeasure (isolatedLabelLaw δ) := by
  unfold isolatedLabelLaw
  infer_instance

theorem isolatedLabel_root_array (δ : Response.ER.UnitInterval) :
    Measure.map (fun z : HalfClockLabels => z.1 []) (isolatedLabelLaw δ) = temporalSiteLabels δ := by
  let eval := fun f : TapeAddress → ℕ → Option Bool × Bool => f []
  have hm : Measurable eval := measurable_pi_apply []
  change Measure.map (eval ∘ Prod.fst) (isolatedLabelLaw δ) = _
  rw [← Measure.map_map hm measurable_fst]
  unfold isolatedLabelLaw
  change Measure.map eval ((Measure.infinitePi (fun _ : TapeAddress => temporalSiteLabels δ)).prod
    (Measure.infinitePi (fun _ : TapeAddress => probeMeasure fairBitLaw))).fst = _
  rw [Measure.fst_prod]
  exact Measure.infinitePi_map_eval _ _

def noRootProposal (L : ℕ) : Set HalfClockLabels := {z | ∀ t<L,(z.1 [] t).1 = none}

theorem noRootProposal_measurable (L : ℕ) : MeasurableSet (noRootProposal L) := by
  change MeasurableSet {z : HalfClockLabels | ∀ t<L,(z.1 [] t).1 = none}
  rw [measurableSet_setOfPred]
  apply Measurable.forall
  intro t
  have hm : Measurable (fun z : HalfClockLabels => (z.1 [] t).1) :=
    measurable_fst.comp ((measurable_pi_apply t).comp ((measurable_pi_apply []).comp measurable_fst))
  exact measurable_const.imp (hm.eq measurable_const)

theorem isolatedLabel_no_proposal_mass (δ : Response.ER.UnitInterval) (L : ℕ) :
    isolatedLabelLaw δ (noRootProposal L) = (ENNReal.ofReal (1-δ.val))^L := by
  let event : Set (Option Bool × Bool) := Prod.fst ⁻¹' {none}
  have hs : MeasurableSet event := (measurableSet_singleton _).preimage measurable_fst
  have ht : MeasurableSet (Set.pi (range L : Set ℕ) (fun _ => event)) :=
    MeasurableSet.pi (range L).countable_toSet (fun _ _ => hs)
  have he : noRootProposal L =
    (fun z : HalfClockLabels => z.1 []) ⁻¹' (Set.pi (range L : Set ℕ) (fun _ => event)) := by
    ext z
    simp [noRootProposal,event,Set.pi]
  have hmap : Measurable (fun z : HalfClockLabels => z.1 []) :=
    (measurable_pi_apply []).comp measurable_fst
  rw [he,← Measure.map_apply hmap ht,isolatedLabel_root_array]
  unfold temporalSiteLabels
  rw [Measure.infinitePi_pi (μ := fun _ : ℕ => probeMeasure (roundLabelLaw δ))
    (s := range L) (t := fun _ => event) (fun _ _ => hs),show probeMeasure (roundLabelLaw δ) event =
    ENNReal.ofReal (1-δ.val) from label_single_no_proposal δ]
  simp

def buildIsolatedHalf (m : MarkedPath × HalfClockLabels) : HalfClockWorld :=
  (bareFromHistory m.1,m.1,m.2)

theorem buildIsolatedHalf_measurable : Measurable buildIsolatedHalf :=
  (bareFromHistory_measurable.comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd)

def isolatedHardRead (i : Fin 3) (r : MarkedPath) : Option Bool :=
  isolatedHard i (bareFromHistory r,r,(fun _ _ => (none,false)),fun _ => false)

theorem isolatedHardRead_measurable (i : Fin 3) : Measurable (isolatedHardRead i) :=
  (isolatedHard_measurable i).comp (bareFromHistory_measurable.prodMk
    (measurable_id.prodMk (measurable_const.prodMk measurable_const)))

theorem isolatedHard_matches (i : Fin 3) (x : MarkedPath × HalfClockLabels) :
    isolatedHard i (buildIsolatedHalf x) = isolatedHardRead i x.1 := by
  unfold isolatedHard isolatedHardRead buildIsolatedHalf
  unfold sceneHardMark sceneIncoming
  rfl

def rawCavityClockKernel (δ : Response.ER.UnitInterval) (i : Fin 3) (L : ℕ) :
    Kernel WholeHalf (ClockStatus (Fin L)) :=
  (halfFullKernel.prod (Kernel.const WholeHalf (isolatedLabelLaw δ))).map
    (isolatedStatus i L ∘ buildIsolatedHalf)

instance (δ : Response.ER.UnitInterval) (i : Fin 3) (L : ℕ) :
    IsMarkovKernel (rawCavityClockKernel δ i L) :=
  ⟨fun p => ⟨by
    have hm := (isolatedStatus_measurable i L).comp buildIsolatedHalf_measurable
    rw [rawCavityClockKernel,Kernel.map_apply _ hm,Measure.map_apply hm MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩⟩

theorem rawCavityClock_fault (δ : Response.ER.UnitInterval) (i : Fin 3) (L : ℕ) :
    ∀ᵐ p ∂wholeBareLaw,(rawCavityClockKernel δ i L) p {.inl false} = ENNReal.ofReal (p 0).val := by
  filter_upwards [halfFullKernel_root_mass] with p hp
  let f := isolatedStatus i L ∘ buildIsolatedHalf
  have hm : Measurable f := (isolatedStatus_measurable i L).comp buildIsolatedHalf_measurable
  have he : f ⁻¹' {Sum.inl false} = (rootWarning ⁻¹' {true}) ×ˢ (Set.univ : Set HalfClockLabels) := by
    ext x
    exact (isolatedStatus_fault i L (buildIsolatedHalf x)).trans (by simp [buildIsolatedHalf])
  change ((halfFullKernel.prod (Kernel.const WholeHalf (isolatedLabelLaw δ))).map f) p {.inl false} = _
  rw [Kernel.map_apply _ hm,Measure.map_apply hm (measurableSet_singleton _),he,
    Kernel.prod_apply,Kernel.const_apply,Measure.prod_prod,measure_univ,mul_one,hp]

def halfSoftEvent (i : Fin 3) : Set MarkedPath := isolatedHardRead i ⁻¹' {none}

theorem rawCavityClock_never_bound (δ : Response.ER.UnitInterval) (i : Fin 3) (L : ℕ) (p : WholeHalf) :
    (rawCavityClockKernel δ i L) p {.inr none} ≤
      halfFullKernel p (halfSoftEvent i) * (ENNReal.ofReal (1-δ.val))^L := by
  let f := isolatedStatus i L ∘ buildIsolatedHalf
  have hm : Measurable f := (isolatedStatus_measurable i L).comp buildIsolatedHalf_measurable
  change ((halfFullKernel.prod (Kernel.const WholeHalf (isolatedLabelLaw δ))).map f) p {.inr none} ≤ _
  rw [Kernel.map_apply _ hm,Measure.map_apply hm (measurableSet_singleton _),Kernel.prod_apply,Kernel.const_apply,
    ← isolatedLabel_no_proposal_mass,← Measure.prod_prod]
  apply measure_mono
  intro x hx
  have h : isolatedStatus i L (buildIsolatedHalf x) = .inr none := hx
  have hh := isolatedStatus_never i L (buildIsolatedHalf x) h
  refine ⟨?_,hh.2⟩
  change isolatedHardRead i x.1 = none
  exact (isolatedHard_matches i x).symm.trans hh.1

#print axioms isolatedLabel_no_proposal_mass
#print axioms rawCavityClock_fault
#print axioms rawCavityClock_never_bound
end Response.SATModel.EnergyBridge