module

public import TrueFourCycleNonincidentPackedLabels
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
noncomputable section

def unpackNonincidentDigits {n ℓ b : ℕ} (c : NonincidentWordCode n ℓ b) :
    List NonincidentStepDigit :=
  let m := List.ofFn fun i : Fin ℓ => decide (∃ j : Fin b,c.2.1 j=i)
  let o := List.ofFn fun i : Fin b => (c.2.2.1 i).val
  let f := List.ofFn fun i : Fin (ℓ-b) => (c.2.2.2 i).val
  (List.ofFn c.1).zip (expandOldFreshLabels m o f)

/-- The finite sum ranges over packed words WITH their omitted options.
A valid decoder gives injectivity of the physical word, so the bound
does not depend on the number of host prefixes realizing the code. -/
theorem nonincident_decoded_paid_roster_count
    {n ℓ b d : ℕ} {W : Type*} [Fintype W]
    (start : Offer) (seen : List ℕ)
    (word : W→List Offer) (skip : W→Finset (Fin ℓ))
    (enc : W→NonincidentPaidCode n ℓ b d)
    (hDecode : ∀ w,NonincidentDecodes start seen (unpackNonincidentDigits (enc w).1) (word w))
    (hSkip : ∀ w,(enc w).2.val=skip w)
    (hKeys : ∀ u v,word u=word v → skip u=skip v → u=v) :
    Fintype.card W≤(3^ℓ*(ℓ+4)^(2*b)*n^(ℓ-b))*((d+1)*(ℓ+1)^d) := by
  have hE : Function.Injective enc := by
    intro u v h
    have hWord : word u=word v := NonincidentDecodes.unique (hDecode u) (by rw [h]; exact hDecode v)
    exact hKeys u v hWord ((hSkip u).symm.trans
      ((congrArg (fun c : NonincidentPaidCode n ℓ b d => c.2.val) h).trans (hSkip v)))
  exact (Fintype.card_le_of_injective enc hE).trans (nonincident_paid_code_count n ℓ b d)

end
end JSP960.TrueFourCycle
