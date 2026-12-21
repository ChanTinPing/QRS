module

public import Response.Regular.BudgetCancel
@[expose] public section

noncomputable section
namespace Response.Regular
variable {B Ω : Type*} [Fintype B] [Fintype Ω] [DecidableEq B] {d : ℕ}

theorem tested_endpoints (c : Ω → B) {ν ρ : Ω → ℝ} {ports : Ω → Fin d → B × B}
    {H T : B → B → ℝ} (law : PortLaw ν ports H) (hd : 0 < (d:ℝ))
    (n : ∀ x, 0 ≤ ν x) (r : ∀ x, 0 < ρ x) (nt : ∀ i j, 0 ≤ T i j)
    (used : ∀ i j, 0 < H i j → 0 < T i j)
    {a : B} (ha : 0 < fiber c ν a) :
    starPath c ports ρ T a 0 = 1 ∧ 0 < starPath c ports ρ T a 1 := by
  have ex : ∃ x, 0 < if c x = a then ν x else 0 := by
    by_contra! f
    exact ha.not_ge (Finset.sum_nonpos fun x _ => f x)
  obtain ⟨x,h⟩ := ex
  split at h
  next e =>
    subst a
    have m : 0 < fiber c ρ (c x) := fiber_pos (fun i => (r i).le) (r x)
    constructor
    · simp [starPath,div_self m.ne']
    · simp only [starPath,one_mul,add_sub_cancel]
      apply div_pos _ m
      apply fiber_pos
      · exact fun y => mul_nonneg (r y).le (Finset.prod_nonneg fun i _ => nt _ _)
      · exact mul_pos (r x) (Finset.prod_pos fun i _ => used _ _ (used_entry law n hd h i))
  next => exact (lt_irrefl _ h).elim

theorem capped_endpoints (c : Ω → B) {ν ρ : Ω → ℝ} {ports : Ω → Fin d → B × B}
    {H J M : B → B → ℝ} {μ : B → ℝ} {rare : B → Bool} {t : ℝ}
    (law : PortLaw ν ports H) (hd : 0 < (d:ℝ))
    (n : ∀ x, 0 ≤ ν x) (r : ∀ x, 0 < ρ x) (s : PortSupport H J μ)
    (g : PairBudget H (productTable J (out H)) M t)
    (norm : ∀ a, 0 < budgetNorm M H J μ rare a)
    {a : B} (ha : 0 < fiber c ν a) :
    let F := starPath c ports ρ (budgetFactor M H J μ rare) a
    F 0 = 1 ∧ 0 < F 1 :=
  tested_endpoints c law hd n r
    (fun i j => div_nonneg (budget_nonneg s g i j) (norm i).le)
    (fun i _ h => div_pos (budget_positive s g h) (norm i)) ha

end Response.Regular
