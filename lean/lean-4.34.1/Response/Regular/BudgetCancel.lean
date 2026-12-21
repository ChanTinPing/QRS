module

public import Response.Regular.BudgetEntropy
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {B Ω : Type*} [Fintype B] [Fintype Ω] [DecidableEq B] {d : ℕ}
variable {H J M : B → B → ℝ} {μ : B → ℝ} {rare : B → Bool}

omit [DecidableEq B] in
theorem budget_normalized (hz : ∀ a, 0 < budgetNorm M H J μ rare a) (a : B) :
    (∑ b, J a b * μ b * budgetFactor M H J μ rare a b) = 1 := by
  simp only [budgetFactor,← mul_div_assoc]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  exact mul_inv_cancel₀ (hz a).ne'

theorem budget_cancel (c : Ω → B) {ρ : Ω → ℝ} {ports : Ω → Fin d → B × B}
    (ref : ∀ a, 0 < fiber c ρ a)
    (law : PortLaw ρ ports (productTable J μ))
    (u : ∀ a, (∑ b, J a b * μ b) = 1)
    (hz : ∀ a, 0 < budgetNorm M H J μ rare a) :
    (∑ a, fiber c ρ a * deriv (starPath c ports ρ (budgetFactor M H J μ rare) a) 0) = 0 := by
  simp_rw [(star_derivative _ _ _ _ _).deriv]
  exact first_cancellation c ref law u (budget_normalized hz)

theorem budget_endpoint (c : Ω → B) (ports : Ω → Fin d → B × B) (ρ : Ω → ℝ) (a : B)
    (nonneg : ∀ x, 0 ≤ ρ x)
    (n : ∀ a b, 0 ≤ budgetFactor M H J μ rare a b) :
    log (budgetLocal c ports ρ M H J μ rare a) =
    log (starPath c ports ρ (budgetFactor M H J μ rare) a 1) := by
  let T := budgetFactor M H J μ rare
  let u := fiber c (fun x => ρ x * ∏ i, T (ports x i).1 (ports x i).2) a
  have s : 0 ≤ u := by
    unfold u fiber
    exact Finset.sum_nonneg fun x _ => by
      split
      · exact mul_nonneg (nonneg x) (Finset.prod_nonneg fun _ _ => n _ _)
      · exact le_rfl
  simp only [starPath,one_mul,add_sub_cancel]
  change log (positiveRatio u (fiber c ρ a)) = log (u/fiber c ρ a)
  rcases s.eq_or_lt with z | p
  · simp [positiveRatio,← z]
  · simp [positiveRatio,p]

end Response.Regular
