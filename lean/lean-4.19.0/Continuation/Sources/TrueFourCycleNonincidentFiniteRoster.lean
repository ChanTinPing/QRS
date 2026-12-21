module

public import TrueFourCycleForwardOmissionRoster
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

/-- One pivot-edge selector per mark; a list of positions for the old
marks; an index in the previously visible roster for each old mark;
and a global vertex label for every fresh mark. There is no exponential
choice of physical clock world: it is computed from the trace. -/
abbrev NonincidentWordCode (n ℓ b : ℕ) :=
  (Fin ℓ→Fin 3) × (Fin b→Fin ℓ) × (Fin b→Fin (ℓ+4)) × (Fin (ℓ-b)→Fin n)

abbrev NonincidentPaidCode (n ℓ b d : ℕ) :=
  NonincidentWordCode n ℓ b × ↥(forwardOmissionChoices ℓ d)

theorem nonincident_word_code_card (n ℓ b : ℕ) :
    Fintype.card (NonincidentWordCode n ℓ b) = 3^ℓ*ℓ^b*(ℓ+4)^b*n^(ℓ-b) := by
  simp [NonincidentWordCode,Fintype.card_fun,mul_assoc]

theorem nonincident_word_code_count (n ℓ b : ℕ) :
    Fintype.card (NonincidentWordCode n ℓ b) ≤ 3^ℓ*(ℓ+4)^(2*b)*n^(ℓ-b) := by
  rw [nonincident_word_code_card]
  have hPower : ℓ^b≤(ℓ+4)^b := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ 3^ℓ*(ℓ+4)^b*(ℓ+4)^b*n^(ℓ-b) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPower))
    _ = _ := by
      rw [show 2*b=b+b by omega,pow_add]
      simp [mul_assoc]

theorem nonincident_paid_code_count (n ℓ b d : ℕ) :
    Fintype.card (NonincidentPaidCode n ℓ b d) ≤
      (3^ℓ*(ℓ+4)^(2*b)*n^(ℓ-b))*((d+1)*(ℓ+1)^d) := by
  classical
  simpa only [NonincidentPaidCode,Fintype.card_prod,Fintype.card_coe] using
    Nat.mul_le_mul (nonincident_word_code_count n ℓ b) (forwardOmissionChoices_card ℓ d)

/-- A decoder need not be total on actual words. Invalid packed arrays
can be rejected; exact recovery on the attached roster suffices. -/
theorem nonincident_actual_roster_count {W : Type*} [Fintype W]
    (n ℓ b d : ℕ) (encode : W→NonincidentPaidCode n ℓ b d)
    (decode : NonincidentPaidCode n ℓ b d→Option W)
    (hRound : ∀ w,decode (encode w)=some w) :
    Fintype.card W ≤ (3^ℓ*(ℓ+4)^(2*b)*n^(ℓ-b))*((d+1)*(ℓ+1)^d) := by
  have hInj : Function.Injective encode := by
    intro u v h
    exact Option.some.inj ((hRound u).symm.trans ((congrArg decode h).trans (hRound v)))
  exact (Fintype.card_le_of_injective encode hInj).trans (nonincident_paid_code_count n ℓ b d)

end
end JSP960.TrueFourCycle
