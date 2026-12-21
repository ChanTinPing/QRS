module

public import SATEnergyRoundedProjectedReadDraft
public import SATEnergyWordPortContinuation
@[expose] public section

/-! Identify the finite weighted marked point probabilities
with the literal projected `markContinuation` at fixed depth and cutoff.
It is only a fixed ideal cylinder input, not a physical matching theorem. -/

noncomputable section
open scoped Classical BigOperators ENNReal Topology
open Finset Filter MeasureTheory Response.ER Response.SATGraph
namespace Response.SATModel.CensusReturn

open EnergyBridge

section Atoms

variable {A W : Type} [Fintype W]

def markedPointProbe (w : W → CountedReport A) (p : AtWordPort A)
    (t : W) (i : Fin (w t).1) : ℝ :=
  if (⟨w t,i⟩ : AtWordPort A) = p then 1 else 0

/-- A genuine in-range marked address contributes its word's full mass,
not its mass divided by the word length. The denominator counts all
marked addresses of the chosen colour. -/
theorem markedColourRead_of_supported_atom
    (w : W ↪ CountedReport A) (ν : W → ℝ) (a : A)
    (x : W) (i : Fin (w x).1) (hi : (w x).2 i = a) :
    markedColourRead w ν a (markedPointProbe w ⟨w x,i⟩) =
      ν x / (∑ t, ν t * (finitePortCount (w t) a : ℝ)) := by
  unfold markedColourRead
  congr 1
  rw [Finset.sum_eq_single x]
  · let i₀ : {j : Fin (w x).1 // (w x).2 j = a} := ⟨i,hi⟩
    have hEq (j : {j : Fin (w x).1 // (w x).2 j = a}) :
        (⟨w x,j.val⟩ : AtWordPort A) = ⟨w x,i⟩ ↔ j = i₀ := by
      constructor
      · intro h
        apply Subtype.ext
        change j.val = i
        cases h
        rfl
      · intro h
        subst j
        rfl
    have hJ : (∑ j : {j : Fin (w x).1 // (w x).2 j = a},
        markedPointProbe w ⟨w x,i⟩ x j.val) = 1 := by
      simp only [markedPointProbe, hEq]
      simp
    rw [hJ,mul_one]
  · intro t _ ht
    have hJ : (∑ j : {j : Fin (w t).1 // (w t).2 j = a},
        markedPointProbe w ⟨w x,i⟩ t j.val) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hj : (⟨w t,j.val⟩ : AtWordPort A) ≠ ⟨w x,i⟩ :=
        fun h => ht (w.injective (congrArg AtWordPort.fst h))
      simp only [markedPointProbe,ite_eq_right hj]
    rw [hJ,mul_zero]
  · intro h
    exact (h (Finset.mem_univ x)).elim

end Atoms

section MarkedLaw

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

abbrev boundedWordValue (D : ℕ) : BoundedWord X D ↪ CountedReport X :=
  ⟨Subtype.val,Subtype.val_injective⟩

abbrev exactClauseValue : ExactClauseWord X ↪ CountedReport X :=
  ⟨exactClauseWord,fun _ _ h => Subtype.ext (Subtype.ext h)⟩

theorem boundedWordFrequency_at_real_atom (μ : Measure (CountedReport X))
    (D : ℕ) (w : BoundedWord X D) :
    boundedWordFrequency μ D w = (μ {w.val}).toReal := by
  have he := comap_subtypeVal_apply (boundedWordSet_measurable (X := X) D) μ
    ({w} : Set (BoundedWord X D))
  change (boundedWordLaw μ D) {w} = μ ((Subtype.val : BoundedWord X D → CountedReport X) '' {w}) at he
  unfold boundedWordFrequency Measure.real
  rw [he,Set.image_singleton]

theorem boundedColourAtom_eq_markContinuation
    (μ : Measure (CountedReport X)) [IsFiniteMeasure μ] (D : ℕ)
    (hD : ∀ᵐ w ∂μ, w.1 ≤ D) (a : X) (ha : 0 < (wordSocketLaw μ).real {a})
    (w : BoundedWord X D) (i : Fin w.val.1) (hi : w.val.2 i = a) :
    markedColourRead Subtype.val (boundedWordFrequency μ D) a
      (markedPointProbe Subtype.val ⟨w.val,i⟩) =
      (markContinuation μ a {⟨w.val,i⟩}).toReal := by
  have hn : (wordSocketLaw μ) {a} ≠ 0 := by
    intro h
    rw [Measure.real,h,ENNReal.toReal_zero] at ha
    exact (lt_irrefl _) ha
  have hd := finiteWord_socket_equation_real μ D hD a
  erw [markedColourRead_of_supported_atom (boundedWordValue D) _ a w i hi,
    ← hd, boundedWordFrequency_at_real_atom, markContinuation_mass μ a hn,
    ite_eq_left hi, ENNReal.toReal_div]
  rfl

theorem exactClauseSocket_read_mass (μ : Measure (CountedReport X)) [IsFiniteMeasure μ]
    (h3 : ∀ᵐ w ∂μ, w.1 = 3) (a : X) :
    (wordSocketLaw μ).real {a} =
      ∑ t : ExactClauseWord X, exactClauseRates μ t * (finitePortCount (exactClauseWord t) a : ℝ) := by
  rw [finiteWord_socket_equation_real μ 3 (h3.mono (fun _ h => h.le)) a]
  exact (exactClauseRates_sum μ h3 (fun t => (boundedWordPorts 3 t a : ℝ))).symm

theorem exactClauseColourAtom_eq_markContinuation
    (μ : Measure (CountedReport X)) [IsFiniteMeasure μ]
    (h3 : ∀ᵐ w ∂μ, w.1 = 3) (a : X) (ha : 0 < (wordSocketLaw μ).real {a})
    (w : ExactClauseWord X) (i : Fin (exactClauseWord w).1) (hi : (exactClauseWord w).2 i = a) :
    markedColourRead exactClauseWord (exactClauseRates μ) a
      (markedPointProbe exactClauseWord ⟨exactClauseWord w,i⟩) =
      (markContinuation μ a {⟨exactClauseWord w,i⟩}).toReal := by
  have hn : (wordSocketLaw μ) {a} ≠ 0 := by
    intro h
    rw [Measure.real,h,ENNReal.toReal_zero] at ha
    exact (lt_irrefl _) ha
  erw [markedColourRead_of_supported_atom exactClauseValue _ a w i hi,
    ← exactClauseSocket_read_mass μ h3 a, exactClauseRates, boundedWordFrequency_at_real_atom,
    markContinuation_mass μ a hn, ite_eq_left hi, ENNReal.toReal_div]
  rfl

end MarkedLaw

section ActualProjection

variable {Y : Type} [Fintype Y] [Nonempty Y]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

theorem actualRoundedVariableColour_atom_tendsto
    (d D : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) (a : Bool × Y)
    (ha : 0 < (wordSocketLaw (cutActualVariableLaw d D φ)).real {a})
    (w : actualVarWordType Y D) (i : Fin w.val.1) (hi : w.val.2 i = a) :
    Tendsto (fun N : ℕ => conditionalMarkedColourRead (actualVariableRoundedRows d D N φ)
      (actualVariableRowsWithDeficit D) a
      (markedPointProbe (actualVariableRowsWithDeficit D) ⟨w.val,i⟩)) atTop
      (𝓝 ((markContinuation (cutActualVariableLaw d D φ) a {⟨w.val,i⟩}).toReal)) := by
  let μ := cutActualVariableLaw d D φ
  let : IsFiniteMeasure μ := cutActualVariableLaw_finite d D hφ
  have hD := cutActualVariable_degree d D φ
  have hz : 0 < realLeftSlots (actualVarWordRates d D φ) (fun v a => finitePortCount v.val a) a := by
    change 0 < ∑ v : actualVarWordType Y D, boundedWordFrequency μ (max D 1) v * finitePortCount v.val a
    erw [← finiteWord_socket_equation_real μ (max D 1) hD a]
    exact ha
  have hN := actualRoundedVariableColourRead_tendsto d D hφ a
    (markedPointProbe (actualVariableRowsWithDeficit D) ⟨w.val,i⟩) hz
  change Tendsto _ atTop (𝓝 (markedColourRead Subtype.val (boundedWordFrequency μ (max D 1)) a
    (markedPointProbe Subtype.val ⟨w.val,i⟩))) at hN
  rwa [boundedColourAtom_eq_markContinuation μ (max D 1) hD a ha w i hi] at hN

omit [Nonempty Y] in
theorem actualRoundedClauseColour_atom_tendsto
    (d : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) (a : Bool × Y)
    (ha : 0 < (wordSocketLaw (cutActualClauseLaw d φ)).real {a})
    (w : ExactClauseWord (Bool × Y)) (i : Fin (exactClauseWord w).1)
    (hi : (exactClauseWord w).2 i = a) :
    Tendsto (fun N : ℕ => conditionalMarkedColourRead (typedCeil N (actualClWordRates d φ))
      exactClauseWord a (markedPointProbe exactClauseWord ⟨exactClauseWord w,i⟩)) atTop
      (𝓝 ((markContinuation (cutActualClauseLaw d φ) a {⟨exactClauseWord w,i⟩}).toReal)) := by
  let μ := cutActualClauseLaw d φ
  let : IsFiniteMeasure μ := cutActualClauseLaw_finite d φ
  have h3 := cutActualClause_exact_degree d hφ
  have hz : 0 < realRightSlots (actualClWordRates d φ) (fun v a => finitePortCount (exactClauseWord v) a) a := by
    change 0 < ∑ v : ExactClauseWord (Bool × Y), exactClauseRates μ v * finitePortCount (exactClauseWord v) a
    rw [← exactClauseSocket_read_mass μ h3 a]
    exact ha
  have hN := actualRoundedClauseColourRead_tendsto d φ a
    (markedPointProbe exactClauseWord ⟨exactClauseWord w,i⟩) hz
  change Tendsto _ atTop (𝓝 (markedColourRead exactClauseWord (exactClauseRates μ) a
    (markedPointProbe exactClauseWord ⟨exactClauseWord w,i⟩))) at hN
  rwa [exactClauseColourAtom_eq_markContinuation μ h3 a ha w i hi] at hN

end ActualProjection

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.actualRoundedVariableColour_atom_tendsto
#print axioms Response.SATModel.CensusReturn.actualRoundedClauseColour_atom_tendsto
