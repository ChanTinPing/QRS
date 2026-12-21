module

public import SATEnergyRoundedWordFactory
@[expose] public section

/-! Exact three-literal clause rows in a true finite projected law.
Bounding a word by length three includes shorter words as possible type
names; its actual degree-three support makes every such rate zero.
Removing zero-rate names does not change the factory's color balance. -/

noncomputable section
open scoped Classical BigOperators ENNReal
open Finset Set MeasureTheory Filter Response.SATGraph
namespace Response.SATModel.CensusReturn

open EnergyBridge

variable {X : Type} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]

abbrev ExactClauseWord (X : Type) := {w : BoundedWord X 3 // w.val.1 = 3}

def exactClauseWord (w : ExactClauseWord X) : CountedReport X := w.val.val

def exactClauseRates (C : Measure (CountedReport X)) (w : ExactClauseWord X) : ℝ :=
  boundedWordFrequency C 3 w.val

theorem shortClauseWordRate_zero (C : Measure (CountedReport X))
    (h3 : ∀ᵐ w ∂C, w.1 = 3) (w : BoundedWord X 3) (hw : w.val.1 ≠ 3) :
    boundedWordFrequency C 3 w = 0 := by
  have hBad : C {y | ¬ y.1 = 3} = 0 := ae_iff.mp h3
  have hz : C {w.val} = 0 := by
    apply le_antisymm _ zero_le
    rw [← hBad]
    exact measure_mono (Set.singleton_subset_iff.mpr hw)
  have heq := comap_subtypeVal_apply (boundedWordSet_measurable (X := X) 3) C
    ({w} : Set (BoundedWord X 3))
  change (boundedWordLaw C 3) {w} = C ((Subtype.val : BoundedWord X 3 → CountedReport X) '' {w}) at heq
  unfold boundedWordFrequency Measure.real
  rw [heq]
  simp only [Set.image_singleton,hz,ENNReal.toReal_zero]

theorem exactClauseRates_sum (C : Measure (CountedReport X))
    (h3 : ∀ᵐ w ∂C, w.1 = 3) (f : BoundedWord X 3 → ℝ) :
    (∑ w : ExactClauseWord X, exactClauseRates C w * f w.val) =
      ∑ w : BoundedWord X 3, boundedWordFrequency C 3 w * f w := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w : BoundedWord X 3 => w.val.1 = 3)]
  have hz : (∑ w : {w : BoundedWord X 3 // w.val.1 ≠ 3}, boundedWordFrequency C 3 w.val * f w.val) = 0 :=
    Finset.sum_eq_zero (fun w _ => by rw [shortClauseWordRate_zero C h3 _ w.property, zero_mul])
  rw [hz, add_zero]
  rfl

theorem actualProjectedWordRates_balance (V C : Measure (CountedReport X))
    [IsFiniteMeasure V] [IsFiniteMeasure C] {D : ℕ}
    (hV : ∀ᵐ w ∂V, w.1 ≤ D) (h3 : ∀ᵐ w ∂C, w.1 = 3)
    (hSockets : wordSocketLaw V = wordSocketLaw C) (a : X) :
    realLeftSlots (boundedWordFrequency V D)
      (fun t a => finitePortCount ((t : BoundedWord X D).val) a) a =
    realRightSlots (exactClauseRates C) (fun t a => finitePortCount (exactClauseWord t) a) a := by
  have hC : ∀ᵐ w ∂C, w.1 ≤ 3 := h3.mono (fun _ h => h.le)
  have hh := real_word_inventory_balanced V C hV hC hSockets a
  unfold realRightSlots at hh ⊢
  rw [show (∑ t : ExactClauseWord X, exactClauseRates C t *
      (finitePortCount (exactClauseWord t) a : ℝ)) =
      ∑ t : BoundedWord X 3, boundedWordFrequency C 3 t * (boundedWordPorts 3 t a : ℝ) from
      exactClauseRates_sum C h3 (fun t => boundedWordPorts 3 t a)]
  exact hh

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.exactClauseRates_sum
#print axioms Response.SATModel.CensusReturn.actualProjectedWordRates_balance
