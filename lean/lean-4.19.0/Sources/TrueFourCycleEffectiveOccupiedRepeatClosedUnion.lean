module

public import TrueFourCycleEffectiveOccupiedRepeatPositionsPayment
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped Classical BigOperators
noncomputable section

/-- The first position and positive separation of two equal path labels.
The closing edge is part of the weight, not part of the union index. -/
def effectiveRepeatPositionRoster (m : ℕ) : Finset (ℕ×ℕ) :=
  ((range (m+1)).product (range (m+1))).filter (fun ab=>0<ab.2 ∧ ab.1+ab.2 ≤ m)

theorem effective_repeat_position_roster_card (m : ℕ) :
    (effectiveRepeatPositionRoster m).card≤(m+1)^2 := by
  unfold effectiveRepeatPositionRoster
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp [pow_two]

theorem effective_closed_repeat_bonferroni_mass {Y : Type*} (R : Finset Y)
    (m : ℕ) (w : Y→ℝ) (hw : ∀ y∈R,0≤w y) (equal : ℕ×ℕ→Y→Prop)
    {B : ℝ} (hB : 0≤B)
    (hPair : ∀ ab∈effectiveRepeatPositionRoster m,(∑ y∈R,if equal ab y then w y else 0)≤B) :
    (∑ y∈R,if ∃ ab∈effectiveRepeatPositionRoster m,equal ab y then w y else 0)≤
      (((m+1:ℕ):ℝ)^2)*B := by
  let A := effectiveRepeatPositionRoster m
  have hPt (y) (hy : y∈R) :
      (if ∃ ab∈A,equal ab y then w y else 0)≤∑ ab∈A,if equal ab y then w y else 0 := by
    by_cases he : ∃ ab∈A,equal ab y
    · rw [ite_eq_left he]
      obtain ⟨ab,hab,hEq⟩ := he
      have h1 := Finset.single_le_sum (s:=A)
        (f:=fun j=>if equal j y then w y else 0) (fun j _=>by by_cases he : equal j y <;> simp [he,hw y hy]) hab
      simpa only [ite_eq_left hEq] using h1
    · rw [ite_eq_right he]
      exact Finset.sum_nonneg (fun j _=>by by_cases he : equal j y <;> simp [he,hw y hy])
  calc
    _ ≤ ∑ y∈R,∑ ab∈A,if equal ab y then w y else 0 :=
      Finset.sum_le_sum (fun y hy=>hPt y hy)
    _ = ∑ ab∈A,∑ y∈R,if equal ab y then w y else 0 := Finset.sum_comm
    _ ≤ ∑ _∈A,B := Finset.sum_le_sum (fun ab hab=>hPair ab hab)
    _ ≤ _ := by
      simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_pow] using
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast effective_repeat_position_roster_card m : (A.card:ℝ)≤(((m+1)^2:ℕ):ℝ)) hB

#print axioms effective_closed_repeat_bonferroni_mass
end
end JSP960.TrueFourCycle

