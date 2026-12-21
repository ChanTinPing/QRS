module

public import SATEnergyActualAppendedRelay
public import SATEnergyActualRootTrace
@[expose] public section

/-!
# The true false-request mass is covered by its proposal and physical slots

A root proposal is independent only of the old marked half and its
hard/soft state; no independence from remaining vacancy is asserted.
The union over clock streams is exactly the finite set of actual signed
occurrences in the bare environment.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Response.ER Response.ER.Probe Response.SATGraph Finset
namespace Response.SATModel.EnergyBridge

def isolatedRootProposal (b : Bool) (t : ℕ) : Set HalfClockLabels :=
  {Z | (Z.1 [] t).1 = some b}

theorem isolatedRootProposal_measurable (b : Bool) (t : ℕ) :
    MeasurableSet (isolatedRootProposal b t) :=
  ((measurable_fst.comp ((measurable_pi_apply t).comp ((measurable_pi_apply []).comp measurable_fst))).eq
    measurable_const).setOf

theorem isolatedRootProposal_exact (δ : UnitInterval) (b : Bool) (t : ℕ) :
    isolatedLabelLaw δ (isolatedRootProposal b t) = ENNReal.ofReal (δ.val/2) := by
  let ev : Set (Option Bool × Bool) := Prod.fst ⁻¹' {some b}
  have hm : Measurable (fun x : HalfClockLabels => x.1 []) :=
    (measurable_pi_apply []).comp measurable_fst
  have ht : Measurable (fun y : ℕ → Option Bool × Bool => y t) := measurable_pi_apply t
  change isolatedLabelLaw δ (((fun y : ℕ → Option Bool × Bool => y t) ∘ (fun x : HalfClockLabels => x.1 [])) ⁻¹' ev) = _
  rw [← Measure.map_apply (ht.comp hm) ((measurableSet_singleton _).preimage measurable_fst),
    ← Measure.map_map ht hm,isolatedLabel_root_array,temporalSiteLabels,Measure.infinitePi_map_eval,probeMeasure_apply]
  have he := avg_joint (actualProposalLaw δ) (fun _ => fairBitLaw)
    (fun a : Option Bool × Bool => if a ∈ ev then (1:ℝ) else 0)
  change ENNReal.ofReal (Probe.avg (joint (actualProposalLaw δ) (fun _ => fairBitLaw))
    (fun a => if a ∈ ev then 1 else 0)) = _
  rw [he]
  have hAvg (u : Option Bool) :
      Probe.avg fairBitLaw (fun v => if (u,v) ∈ ev then (1:ℝ) else 0) =
        if u = some b then 1 else 0 := by
    by_cases h : u=some b <;> simp [ev,h]
  simp_rw [hAvg]
  unfold Probe.avg
  simp [actualProposalLaw,mul_ite]

theorem actualRootAsk_false_union (δ : UnitInterval) (p : WholeHalf) (i : Fin 3) (t : ℕ)
    (hOwn : ∀ᵐ r ∂halfFullKernel p,bareFromHistory r=p) :
    (physicalRoundInput δ) p (actualAskEvent i t false) ≤
      (halfFullKernel p (halfSoftEvent i))*ENNReal.ofReal (δ.val/2) +
      ∑ j : Fin (actualArm p true).1,(physicalRoundInput δ) p (markedRelayEvent i j.val t) := by
  let μ := (physicalRoundInput δ) p
  let A := halfSoftEvent i ×ˢ isolatedRootProposal false t
  let U := fun j : Fin (actualArm p true).1 => markedRelayEvent i j.val t
  have hA : ∀ᵐ x ∂μ,bareFromHistory x.1=p := by
    rw [show μ = (halfFullKernel p).prod (isolatedLabelLaw δ) by
      unfold μ physicalRoundInput
      rw [Kernel.prod_apply,Kernel.const_apply]]
    exact Measure.quasiMeasurePreserving_fst.ae hOwn
  have hsub : ∀ᵐ x ∂μ,x ∈ actualAskEvent i t false → x ∈ A ∪ ⋃ j,U j := by
    filter_upwards [hA] with x hx
    intro hxAsk
    let w := inputClockWorld i x
    have hr : trueCavityReq w (actualClockHistory w (t+1)) none i t false := hxAsk.2
    obtain hP|⟨j,hj⟩ := (rootRequest_split_direction w i (t+1) t false).mp hr
    · apply Or.inl
      refine ⟨hxAsk.1.1,?_⟩
      change (x.2.1 [] t).1 = some false
      simpa [w,inputClockWorld,isolateClockHalf,trueProposal,buildIsolatedHalf] using hP
    · have hbare : tripleBareAt w.1.1 i = p := (isolateClockHalf_bare i _).trans hx
      have hcast : (actualArm (tripleBareAt w.1.1 i) (!false)).1 = (actualArm p true).1 :=
        congrArg (fun q => (actualArm q true).1) hbare
      exact Or.inr (Set.mem_iUnion.mpr ⟨Fin.cast hcast j,hxAsk.1,hj⟩)
  calc
    _ ≤ μ (A ∪ ⋃ j,U j) := measure_mono_ae hsub
    _ ≤ μ A+μ (⋃ j,U j) := measure_union_le _ _
    _ ≤ μ A+∑ j,μ (U j) := add_le_add le_rfl (by simpa using measure_iUnion_le (μ:=μ) U)
    _ = _ := by
      rw [show μ A = halfFullKernel p (halfSoftEvent i)*ENNReal.ofReal (δ.val/2) by
        unfold μ A physicalRoundInput
        rw [Kernel.prod_apply,Kernel.const_apply,Measure.prod_prod,isolatedRootProposal_exact]]

#print axioms isolatedRootProposal_exact
#print axioms actualRootAsk_false_union
end Response.SATModel.EnergyBridge
