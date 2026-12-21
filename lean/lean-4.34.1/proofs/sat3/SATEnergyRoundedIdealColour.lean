module

public import SATEnergyIntegerWordSockets
public import SATEnergyAdaptiveLocal
@[expose] public section

/-! The ideal finite read of a supported color is exactly the
size-biased word/position average of the rounded macro. This is an
identity for one fresh read; it asserts no independence of a transcript. -/

noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
namespace Response.SATModel.CensusReturn

open EnergyBridge

variable {A W : Type} [Fintype W]

theorem average_realRoundedColourFibre (c : W → ℕ) (w : W → CountedReport A) (a : A)
    [Nonempty {q : CountedWordPorts c w // countedWordPortColour c w q = a}]
    (f : (t : W) → Fin (w t).1 → ℝ) :
    Probe.avg (Probe.uniform {q : CountedWordPorts c w // countedWordPortColour c w q = a})
      (fun q => f q.val.1.1 q.val.2) =
      (∑ t, (c t : ℝ) * ∑ i : {i : Fin (w t).1 // (w t).2 i = a}, f t i.val) /
        (∑ t, c t * finitePortCount (w t) a : ℕ) := by
  let e := countedWordColourFibreEquiv c w a
  let g := fun z : (Σ t : W, Fin (c t) × {i : Fin (w t).1 // (w t).2 i = a}) =>
    f z.1 z.2.2.val
  have hsum : (∑ q : {q : CountedWordPorts c w // countedWordPortColour c w q = a},
      f q.val.1.1 q.val.2) =
      ∑ t, (c t : ℝ) * ∑ i : {i : Fin (w t).1 // (w t).2 i = a}, f t i.val := by
    trans ∑ z, g z
    · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    · simp [g,Fintype.sum_sigma,Fintype.sum_prod_type,nsmul_eq_mul]
  unfold Probe.avg Probe.uniform
  rw [← Finset.mul_sum, hsum, ← Nat.card_eq_fintype_card, countedWordPortColour_count]
  ring

/-- The same exact identity expressed as conditioning the actual uniform
literal address, with a genuinely nonempty color class. -/
theorem conditional_realRoundedColourRead (c : W → ℕ) (w : W → CountedReport A) (a : A)
    [Nonempty {q : CountedWordPorts c w // countedWordPortColour c w q = a}]
    (f : (t : W) → Fin (w t).1 → ℝ) :
    let : Nonempty (CountedWordPorts c w) :=
      ⟨(Classical.choice (inferInstance : Nonempty
        {q : CountedWordPorts c w // countedWordPortColour c w q = a})).val⟩
    Probe.avg (after (Probe.uniform (CountedWordPorts c w))
      (keep (fun q => countedWordPortColour c w q = a))) (fun q => f q.1.1 q.2) =
      (∑ t, (c t : ℝ) * ∑ i : {i : Fin (w t).1 // (w t).2 i = a}, f t i.val) /
        (∑ t, c t * finitePortCount (w t) a : ℕ) := by
  let : Nonempty (CountedWordPorts c w) :=
    ⟨(Classical.choice (inferInstance : Nonempty
      {q : CountedWordPorts c w // countedWordPortColour c w q = a})).val⟩
  dsimp only
  rw [uniform_actual_history_fibre]
  exact average_realRoundedColourFibre c w a f

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.conditional_realRoundedColourRead
