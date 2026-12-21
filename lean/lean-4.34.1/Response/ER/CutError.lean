module

public import Response.ER.Cut
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Cut
variable {ι Γ : Type}

/-- Uniform comparison on the *same* parameter and every pair query.
This is stronger information than a bound on a mixed scalar readout. -/
def Below (C D : Cut ι) (δ : ℝ) :=
  C.mass ≤ exp δ * D.mass ∧ ∀ i j, C.after i j ≤ exp δ * D.after i j

theorem Below.weaken {C D : Cut ι} {δ ε : ℝ} (h : Below C D δ) (he : δ ≤ ε) :
    Below C D ε :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) D.nonneg),
    fun i j => (h.2 i j).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (D.after_mem i j).1)⟩

theorem Below.raise {C D : Cut ι} {δ : ℝ} (h : Below C D δ) (n : ℕ) :
    Below (C.raise n) (D.raise n) (δ * alpha n) := by
  constructor
  · change C.mass^(alpha n) ≤ exp (δ * alpha n) * D.mass^(alpha n)
    rw [Real.exp_mul,← Real.mul_rpow (exp_pos _).le D.nonneg]
    exact rpow_le_rpow C.nonneg h.1 (alpha_pos _).le
  intro i j
  rw [after_raise,after_raise,Real.exp_mul,← Real.mul_rpow (exp_pos _).le (D.after_mem i j).1]
  exact rpow_le_rpow (C.after_mem i j).1 (h.2 i j) (alpha_pos _).le

theorem below_pool (s : Finset Γ) (w : Γ → ℝ) (hw : ∀ i, 0 ≤ w i)
    {C D : Γ → Cut ι} {δ : ℝ} (h : ∀ a ∈ s, Below (C a) (D a) δ) :
    Below (pool s w hw C) (pool s w hw D) δ := by
  constructor
  · simp only [pool,mul_sum]
    apply sum_le_sum
    intro a ha
    rw [mul_left_comm (exp δ)]
    exact mul_le_mul_of_nonneg_left (h a ha).1 (hw a)
  intro i j
  rw [after_pool,after_pool,mul_sum]
  apply sum_le_sum
  intro a ha
  rw [mul_left_comm (exp δ)]
  exact mul_le_mul_of_nonneg_left ((h a ha).2 i j) (hw a)

theorem level_error (s : Finset Γ) (w : Γ → ℝ) (hw : ∀ i, 0 ≤ w i)
    {C D : Γ → Cut ι} {δ : ℝ} (h : ∀ a ∈ s, Below (C a) (D a) δ)
    (n : ℕ) :
    Below ((pool s w hw C).raise n) ((pool s w hw D).raise n) (δ * alpha n) :=
  (below_pool s w hw h).raise n
end Response.ER.Cut
