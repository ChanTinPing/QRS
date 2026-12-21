module

public import Response.Regular.SingleJump
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem jump_order_bound (hk : 1 ≤ (Fintype.card C:ℝ)) (i j : Option C) :
    |jumpOrder i j| ≤ (Fintype.card C:ℝ) ∧ (i ≠ none → |jumpOrder i j| ≤ 1) := by
  cases i <;> cases j
  · simp [jumpOrder]
  · simp [jumpOrder,abs_of_nonpos (sub_nonpos.mpr hk)]
  · simp [jumpOrder]
  · simp only [jumpOrder]
    split <;> simp [hk]

theorem double_jump {v : Labels C → Labels C → ℝ} {V E : Labels C → ℝ} {ε : ℝ}
    (hk : 1 ≤ (Fintype.card C:ℝ)) (nn : ∀ a, 0 ≤ V a) (h : SoftLines v V E ε)
    (a : Labels C) :
    let k := (Fintype.card C:ℝ)
    let z := reciprocalRoot k
    let f : Labels C := (none,none)
    |∑ b, v f b * jumpOrder a.1 b.1 * jumpOrder a.2 b.2| ≤
      448*k^2*z*V f + 448*k^3*z*V a := by
  intro k z f
  have d := (h f rfl).1
  have p : 0 ≤ z := (root_scale hk).1.le
  have e (w : ℝ) (n : 0 ≤ w)
      (bd : ∀ b : Labels C, |jumpOrder a.1 b.1| * |jumpOrder a.2 b.2| ≤ w) :
      |∑ b, v f b * jumpOrder a.1 b.1 * jumpOrder a.2 b.2| ≤ 448*k*z*V f*w := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right d n)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro b _
    rw [abs_mul,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bd b) (abs_nonneg _)
  by_cases u : a = f
  · subst a
    refine le_add_of_nonneg_of_le (by have := nn f; positivity) ?_
    have m := e (k^2) (sq_nonneg k) fun b => by
      rw [sq]
      exact mul_le_mul (jump_order_bound hk _ _).1 (jump_order_bound hk _ _).1 (abs_nonneg _)
        (by positivity)
    exact m.trans_eq (by ring)
  · refine le_add_of_le_of_nonneg ?_ (by have := nn a; positivity)
    have m := e k (by positivity) fun b => by
      obtain ⟨x,y⟩ := jump_order_bound hk a.1 b.1
      obtain ⟨w,t⟩ := jump_order_bound hk a.2 b.2
      by_cases l : a.1 = none
      · have r : a.2 ≠ none := fun h => u (Prod.ext l h)
        exact (mul_le_of_le_one_right (abs_nonneg _) (t r)).trans x
      · exact (mul_le_of_le_one_left (abs_nonneg _) (y l)).trans w
    exact m.trans_eq (by ring)

end Response.Regular
