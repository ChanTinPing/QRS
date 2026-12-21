module

public import SATEnergyActualDownwardWarnings
@[expose] public section

/-!
# Almost sure consistency of the full rooted clause scene

All three full marked halves in the physical clause-root experiment use
their own sampled bare environments and carry simultaneously legal
warnings. The testing clause gives a compatible incoming bit at each
root, so no contradiction appears at any named descendant edge.
-/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

def historyLocallyLegal (r : MarkedPath) : Prop :=
  ∀ a : TapeAddress,a ∈ boundedAddresses (a.length+1) (r 0).1 → completeLocalLegal r a

theorem historyLocallyLegal_measurable : Measurable historyLocallyLegal := by
  apply Measurable.forall
  intro a
  have hm : Measurable (fun r : MarkedPath => a ∈ boundedAddresses (a.length+1) (r 0).1) :=
    (measurable_finset_mem a).comp ((boundedAddresses_measurable (a.length+1)).comp bareFromHistory_measurable)
  exact hm.imp (completeLocalLegal_measurable a)

theorem halfFullKernel_local :
    ∀ᵐ p ∂wholeBareLaw,∀ᵐ r ∂halfFullKernel p,historyLocallyLegal r := by
  apply Measure.ae_ae_of_ae_compProd (μ := wholeBareLaw) (κ := halfFullKernel)
    (p := fun x : WholeHalf × MarkedPath => historyLocallyLegal x.2)
  rw [halfFullKernel_exact]
  have hf : Measurable (fun r : MarkedPath => (bareFromHistory r,r)) :=
    bareFromHistory_measurable.prodMk measurable_id
  exact (ae_map_iff hf.aemeasurable
    ((historyLocallyLegal_measurable.comp measurable_snd).setOf)).mpr jointBareWarningLaw_all_local_legal

theorem tripleMarkAt_measurable (i : Fin 3) : Measurable (fun p => tripleMarkAt p i) := by
  by_cases h : i.val=0
  · simpa [tripleMarkAt,h] using (measurable_fst : Measurable (Prod.fst : MarkedTriple → MarkedPath))
  · by_cases h' : i.val=1
    · simpa [tripleMarkAt,h,h',Function.comp_def] using
        (measurable_fst.comp (measurable_snd : Measurable (Prod.snd : MarkedTriple → _)))
    · simpa [tripleMarkAt,h,h',Function.comp_def] using
        (measurable_snd.comp (measurable_snd : Measurable (Prod.snd : MarkedTriple → _)))

section Keep
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (K : Kernel A B) (S : Set B) (hS : MeasurableSet S)

theorem keepKernel_preserves_ae (p : A) {P : B → Prop} (h : ∀ᵐ x ∂K p,P x) :
    ∀ᵐ x ∂keepKernel K S hS p,P x := by
  change ∀ᵐ x ∂(if K p S = 0 then K p else (K p S)⁻¹ • (K p).restrict S),P x
  by_cases hz : K p S = 0
  · rwa [ite_eq_left hz]
  · rw [ite_eq_right hz]
    exact Measure.ae_smul_measure (ae_restrict_of_ae h) _

theorem keepKernel_kept (p : A) (h : K p S ≠ 0) : ∀ᵐ x ∂keepKernel K S hS p,x ∈ S := by
  change ∀ᵐ x ∂(if K p S = 0 then K p else (K p S)⁻¹ • (K p).restrict S),x ∈ S
  rw [ite_eq_right h]
  exact Measure.ae_smul_measure (ae_restrict_mem hS) _
end Keep

def matchedHalfCondition (x : WholeHalf × MarkedPath) : Prop :=
  bareFromHistory x.2 = x.1 ∧ historyLocallyLegal x.2

theorem matchedHalfCondition_measurable : Measurable matchedHalfCondition := by
  exact ((bareFromHistory_measurable.comp measurable_snd).eq measurable_fst).and
    (historyLocallyLegal_measurable.comp measurable_snd)

theorem halfMatched_ae :
    ∀ᵐ p ∂wholeBareLaw,∀ᵐ r ∂halfFullKernel p,matchedHalfCondition (p,r) := by
  filter_upwards [halfFullKernel_owns_bare,halfFullKernel_local] with p hp hq
  exact hp.and hq

def sceneMatches (x : RootClauseScene) : Prop :=
  x.2 ∈ allFalseMarksᶜ ∧ ∀ i : Fin 3,matchedHalfCondition (tripleBareAt x.1 i,tripleMarkAt x.2 i)

theorem sceneMatches_measurable : MeasurableSet {x | sceneMatches x} := by
  change MeasurableSet (Prod.snd ⁻¹' allFalseMarksᶜ ∩
    {x : RootClauseScene | ∀ i : Fin 3, matchedHalfCondition (tripleBareAt x.1 i,tripleMarkAt x.2 i)})
  refine (allFalseMarks_measurable.compl.preimage measurable_snd).inter ?_
  apply Measurable.setOf
  apply Measurable.forall
  intro i
  exact matchedHalfCondition_measurable.comp
    (((tripleBareAt_measurable i).comp measurable_fst).prodMk ((tripleMarkAt_measurable i).comp measurable_snd))

theorem actualRootedClause_matches :
    ∀ᵐ x ∂rootedClauseWarningLaw,sceneMatches x := by
  apply Measure.ae_compProd_of_ae_ae sceneMatches_measurable
  have h' : ∀ᵐ p ∂wholeBareLaw.prod wholeBareLaw,
      (∀ᵐ r ∂halfFullKernel p.1,matchedHalfCondition (p.1,r)) ∧
      (∀ᵐ r ∂halfFullKernel p.2,matchedHalfCondition (p.2,r)) :=
    (Measure.quasiMeasurePreserving_fst.ae halfMatched_ae).and
      (Measure.quasiMeasurePreserving_snd.ae halfMatched_ae)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae halfMatched_ae,
    Measure.quasiMeasurePreserving_snd.ae h',rawClauseKernel_normalizer] with p h₀ hpair hz
  rcases hpair with ⟨h₁,h₂⟩
  have ht : ∀ᵐ r ∂rawClauseKernel p,∀ i : Fin 3,
      matchedHalfCondition (tripleBareAt p i,tripleMarkAt r i) := by
    rw [rawClauseKernel,Kernel.parallelComp_apply,Kernel.parallelComp_apply]
    have hh : ∀ᵐ r ∂(halfFullKernel p.2.1).prod (halfFullKernel p.2.2),
        matchedHalfCondition (p.2.1,r.1) ∧ matchedHalfCondition (p.2.2,r.2) :=
      (Measure.quasiMeasurePreserving_fst.ae h₁).and (Measure.quasiMeasurePreserving_snd.ae h₂)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₀,
      Measure.quasiMeasurePreserving_snd.ae hh] with r hA hB
    intro i
    fin_cases i
    · exact hA
    · exact hB.1
    · exact hB.2
  have hw : rawClauseKernel p allFalseMarksᶜ ≠ 0 := by
    rw [hz.1]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hz.2)
  exact (keepKernel_kept rawClauseKernel _ allFalseMarks_measurable.compl p hw).and
    (keepKernel_preserves_ae rawClauseKernel _ allFalseMarks_measurable.compl p ht)

def rootReceives (p : MarkedTriple) (i : Fin 3) : Prop :=
  ∀ j : Fin 3,j ≠ i → warningRead (tripleMarkAt p j) [] = true

theorem rootReceives_measurable (i : Fin 3) : Measurable (fun p => rootReceives p i) := by
  apply Measurable.forall
  intro j
  exact measurable_const.imp (((warningRead_measurable []).comp (tripleMarkAt_measurable j)).eq measurable_const)

theorem rootIncoming_compatible (p : MarkedTriple) (h : p ∈ allFalseMarksᶜ) (i : Fin 3) :
    ¬ (warningRead (tripleMarkAt p i) [] = true ∧ rootReceives p i) := by
  rintro ⟨hw,hh⟩
  have hall (j : Fin 3) : warningRead (tripleMarkAt p j) [] = true := by
    by_cases hj : j=i
    · exact hj.symm ▸ hw
    · exact hh j hj
  exact h ⟨hall 0,hall 1,hall 2⟩

def sceneIncoming (x : RootClauseScene) (v : PhysicalRootVariable) :=
  receivedWarning (tripleMarkAt x.2 v.1) (rootReceives x.2 v.1) v.2

theorem sceneIncoming_measurable (v : PhysicalRootVariable) :
    Measurable (fun x => sceneIncoming x v) :=
  receivedWarning_measurable _ ((tripleMarkAt_measurable v.1).comp measurable_snd) _
    ((rootReceives_measurable v.1).comp measurable_snd) v.2

theorem actualSceneIncoming_compatible (x : RootClauseScene) (h : sceneMatches x)
    (v : PhysicalRootVariable) (hv : rootVariableExists x.1 v) :
    ¬(warningRead (tripleMarkAt x.2 v.1) v.2 = true ∧ sceneIncoming x v) := by
  have hm := h.2 v.1
  apply receivedWarning_compatible _ _ (rootIncoming_compatible x.2 h.1 v.1) hm.2
  change v.2 ∈ boundedAddresses v.2.length (bareFromHistory (tripleMarkAt x.2 v.1))
  rwa [hm.1]

#print axioms actualRootedClause_matches
#print axioms sceneIncoming_measurable
#print axioms actualSceneIncoming_compatible
end Response.SATModel.EnergyBridge