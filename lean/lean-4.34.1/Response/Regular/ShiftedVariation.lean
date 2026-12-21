module

public import Response.Regular.ShiftedRestriction
@[expose] public section

noncomputable section
namespace Response.Regular
variable {B : Type*} [Fintype B]

theorem shifted_variation (m y P v : B → ℝ)
    (np : ∀ b, 0 ≤ P b) (norm : ∑ b, P b = 1) (floor : 1/16 ≤ ∑ b, m b)
    (h : ∀ b, v b = m b/(∑ j, m j) - P b) :
    let R := (∑ b, |m b-y b|) + (∑ b, |y b-P b|)
    |(∑ b, m b)-1| ≤ R ∧ (∑ b, |v b|) ≤ 32*R := by
  intro R
  have e : |(∑ b, m b)-1| ≤ R := by
    rw [← norm,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold R
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => abs_sub_le _ _ _
  refine ⟨e,?_⟩
  have z (b) := shifted_restriction {b} m y P v np floor h
  simp only [Finset.sum_singleton] at z
  have a := Finset.sum_le_sum (s:=Finset.univ) fun b _ => z b
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,norm,one_mul,Finset.sum_add_distrib] at a
  unfold R at *
  linarith only [e,a]

theorem raw_shift (H J M : B → B → ℝ) (μ : B → ℝ) (rare : B → Bool) (a b : B) :
    J a b * μ b * (budgetFactor M H J μ rare a b - 1) =
    rawRow M H J μ rare a b / (∑ j, rawRow M H J μ rare a j) - J a b * μ b := by
  unfold budgetFactor rawRow budgetNorm
  ring

end Response.Regular
