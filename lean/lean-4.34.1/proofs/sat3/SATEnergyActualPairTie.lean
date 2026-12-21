module

public import SATEnergyActualLabelSelection
public import SATEnergyActualRoundMass
@[expose] public section

/-!
# The exact two-side adoption atom at a legal planted clause

The marked clause atom tests two different soft endpoints, hence
cannot belong to the all-hard-false forbidden event. Its probability
is exactly the product of the two cavity time-atom masses divided by
the original clause normalizer. Each field and each label here reads
the actual draw, not a fitted abstract law.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Response.ER Finset
namespace Response.SATModel.EnergyBridge

def branchClockEvent (i : Fin 3) (L : ℕ) (t : Option (Fin L)) : Set MarkAndLabels :=
  (isolatedStatus i L ∘ buildIsolatedHalf) ⁻¹' {Sum.inr t}

theorem branchClockEvent_measurable (i : Fin 3) (L : ℕ) (t : Option (Fin L)) :
    MeasurableSet (branchClockEvent i L t) :=
  (measurableSet_singleton _).preimage ((isolatedStatus_measurable i L).comp buildIsolatedHalf_measurable)

theorem branchClockEvent_mass (δ : UnitInterval) (i : Fin 3) (L : ℕ) (t : Option (Fin L)) (p : WholeHalf) :
    (physicalRoundInput δ) p (branchClockEvent i L t) =
      (rawCavityClockKernel δ i L) p {Sum.inr t} := by
  have hm : Measurable (isolatedStatus i L ∘ buildIsolatedHalf) :=
    (isolatedStatus_measurable i L).comp buildIsolatedHalf_measurable
  unfold rawCavityClockKernel
  rw [Kernel.map_apply _ hm,Measure.map_apply hm (measurableSet_singleton _)]
  rfl

def rawClausePairAtom (i j : Fin 3) (L : ℕ) (t : Option (Fin L)) : Set (MarkedTriple × ClockSiteLabels) :=
  {x | (tripleMarkAt x.1 i,clockLabelsAt x.2 i) ∈ branchClockEvent i L t ∧
    (tripleMarkAt x.1 j,clockLabelsAt x.2 j) ∈ branchClockEvent j L t}

theorem markAt_measurable (i : Fin 3) : Measurable (fun p : MarkedTriple => tripleMarkAt p i) := by
  fin_cases i
  · exact measurable_fst
  · exact measurable_fst.comp measurable_snd
  · exact measurable_snd.comp measurable_snd

theorem clockLabelsAt_measurable (i : Fin 3) : Measurable (fun z : ClockSiteLabels => clockLabelsAt z i) := by
  have h₁ : Measurable (fun z : ClockSiteLabels => fun l : TapeAddress => z.1 (i,l)) :=
    Measurable.of_eval (fun l => (measurable_pi_apply (i,l)).comp measurable_fst)
  have h₂ : Measurable (fun z : ClockSiteLabels => fun l : TapeAddress => z.2 (i,l)) :=
    Measurable.of_eval (fun l => (measurable_pi_apply (i,l)).comp measurable_snd)
  exact h₁.prodMk h₂

theorem rawClausePairAtom_measurable (i j : Fin 3) (L : ℕ) (t : Option (Fin L)) :
    MeasurableSet (rawClausePairAtom i j L t) :=
  ((branchClockEvent_measurable i L t).preimage
    (((markAt_measurable i).comp measurable_fst).prodMk ((clockLabelsAt_measurable i).comp measurable_snd))).inter
  ((branchClockEvent_measurable j L t).preimage
    (((markAt_measurable j).comp measurable_fst).prodMk ((clockLabelsAt_measurable j).comp measurable_snd)))

theorem rawClausePairAtom_is_legal (i j : Fin 3) (L : ℕ) (t : Option (Fin L)) :
    rawClausePairAtom i j L t ⊆ allFalseMarksᶜ ×ˢ (Set.univ : Set ClockSiteLabels) := by
  intro x hx
  refine ⟨?_,Set.mem_univ _⟩
  intro hf
  have hw : rootWarning (tripleMarkAt x.1 i) = true := by
    fin_cases i
    · exact hf.1
    · exact hf.2.1
    · exact hf.2.2
  have hb : isolatedStatus i L (buildIsolatedHalf (tripleMarkAt x.1 i,clockLabelsAt x.2 i)) = Sum.inl false :=
    (isolatedStatus_fault i L _).mpr hw
  have ht : isolatedStatus i L (buildIsolatedHalf (tripleMarkAt x.1 i,clockLabelsAt x.2 i)) = Sum.inr t :=
    hx.1
  rw [hb] at ht
  cases ht

theorem rawClausePairAtom_independent (δ : UnitInterval) (p : BareTriple) (i j : Fin 3) (h : i≠j)
    (L : ℕ) (t : Option (Fin L)) :
    ((rawClauseKernel p).prod (actualClockLabelLaw δ)) (rawClausePairAtom i j L t) =
      (rawCavityClockKernel δ i L) (tripleBareAt p i) {Sum.inr t} *
        (rawCavityClockKernel δ j L) (tripleBareAt p j) {Sum.inr t} := by
  let E : Fin 3 → Set MarkAndLabels := fun k => if k=i ∨ k=j then branchClockEvent k L t else Set.univ
  have hm (k : Fin 3) : MeasurableSet (E k) := by
    unfold E
    split
    · exact branchClockEvent_measurable _ _ _
    · exact MeasurableSet.univ
  let μ := fun k : Fin 3 => halfFullKernel (tripleBareAt p k)
  let ν := isolatedLabelLaw δ
  have hRaw : rawClauseKernel p = (μ 0).prod ((μ 1).prod (μ 2)) := by
    unfold rawClauseKernel
    rw [Kernel.parallelComp_apply,Kernel.parallelComp_apply]
    rfl
  let F := fun x : MarkedTriple × ClockSiteLabels =>
    ((x.1.1,clockLabelsAt x.2 0),(x.1.2.1,clockLabelsAt x.2 1),(x.1.2.2,clockLabelsAt x.2 2))
  have hF : MeasurePreserving F ((rawClauseKernel p).prod (actualClockLabelLaw δ))
      (((μ 0).prod ν).prod (((μ 1).prod ν).prod ((μ 2).prod ν))) := by
    rw [hRaw]
    exact (labelTriple_regroup (μ 0) (μ 1) (μ 2) ν).comp
      (measurePreserving_pair (MeasurePreserving.id _) (tripleClockLabels_law δ (Equiv.refl _)))
  have ht : rawClausePairAtom i j L t = F ⁻¹' (E 0 ×ˢ (E 1 ×ˢ E 2)) := by
    ext x
    have hk (k : Fin 3) : (tripleMarkAt x.1 k,clockLabelsAt x.2 k) ∈ E k ↔
        (k=i ∨ k=j → (tripleMarkAt x.1 k,clockLabelsAt x.2 k) ∈ branchClockEvent k L t) := by
      by_cases hk : k=i ∨ k=j <;> simp [E,hk]
    have hAll : x ∈ F ⁻¹' (E 0 ×ˢ (E 1 ×ˢ E 2)) ↔
        ∀ k : Fin 3,(tripleMarkAt x.1 k,clockLabelsAt x.2 k) ∈ E k := by
      constructor
      · intro hx k
        fin_cases k
        · exact hx.1
        · exact hx.2.1
        · exact hx.2.2
      · intro hh
        exact ⟨hh 0,hh 1,hh 2⟩
    rw [hAll]
    simp_rw [hk]
    change ((_ ∈ _ ∧ _ ∈ _)) ↔ _
    exact ⟨fun h k hk => hk.elim (fun he => he.symm ▸ h.1) (fun he => he.symm ▸ h.2),
      fun h => ⟨h i (Or.inl rfl),h j (Or.inr rfl)⟩⟩
  rw [ht,← Measure.map_apply hF.measurable ((hm 0).prod ((hm 1).prod (hm 2))),hF.map_eq,
    Measure.prod_prod,Measure.prod_prod]
  have hRead (k : Fin 3) : ((μ k).prod ν) (E k) =
      if k=i ∨ k=j then (rawCavityClockKernel δ k L) (tripleBareAt p k) {Sum.inr t} else 1 := by
    unfold E
    split_ifs
    · have he := branchClockEvent_mass δ k L t (tripleBareAt p k)
      rw [physicalRoundInput,Kernel.prod_apply,Kernel.const_apply] at he
      exact he
    · exact measure_univ
  rw [hRead,hRead,hRead]
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> exact mul_comm _ _

theorem actualClausePairAtom_conditional (δ : UnitInterval) (i j : Fin 3) (h : i≠j)
    (L : ℕ) (t : Option (Fin L)) :
    ∀ᵐ p ∂clauseBareLaw,
      (((clauseLegalMeasure p).prod (actualClockLabelLaw δ)) (rawClausePairAtom i j L t)).toReal =
        (actualMeasuredClock δ i L).softAt t (tripleBareAt p i) *
        (actualMeasuredClock δ j L).softAt t (tripleBareAt p j) /
          (1-((p.1 0).val*(p.2.1 0).val*(p.2.2 0).val)) := by
  have hLift (k : Fin 3) : ∀ᵐ p ∂clauseBareLaw,
      (actualMeasuredClock δ k L).record (tripleBareAt p k) =
        branchRawClock δ k L (tripleBareAt p k) := by
    have hk := actualMeasuredClock_ae δ k L
    fin_cases k
    · exact Measure.quasiMeasurePreserving_fst.ae hk
    · exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hk)
    · exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hk)
  filter_upwards [rawClauseKernel_normalizer,hLift i,hLift j] with p hp hi hj
  have hn : rawClauseKernel p allFalseMarksᶜ ≠ 0 := by
    rw [hp.1]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hp.2)
  change (((keepKernel rawClauseKernel allFalseMarksᶜ allFalseMarks_measurable.compl p).prod
    (actualClockLabelLaw δ)) (rawClausePairAtom i j L t)).toReal = _
  rw [keepWithLabels_mass _ _ allFalseMarks_measurable.compl _ hn (rawClausePairAtom_measurable _ _ _ _)
    (rawClausePairAtom_is_legal _ _ _ _),hp.1,rawClausePairAtom_independent δ p i j h,
    ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.2.le]
  unfold MeasuredClock.softAt
  rw [hi,hj]
  rfl

#print axioms rawClausePairAtom_independent
#print axioms actualClausePairAtom_conditional
end Response.SATModel.EnergyBridge
