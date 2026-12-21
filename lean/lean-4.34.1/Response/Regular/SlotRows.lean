module

public import Response.Regular.SlotStep
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

omit [Fintype X] in
theorem degree (f : X → Fin (n+1) → A × A) (x : X) :
    (∑ b, counts f b x) = ((n+1:ℕ):ℝ) := by
  unfold counts siteCount
  rw [sum_comm]
  simp

omit [Fintype A] in
theorem symmetric (f : X → Fin (n+1) → A × A) (p : X → ℝ) (a b : A × A) :
    pairs f p a b = pairs f p b a := by
  refine sum_congr rfl fun x _ => ?_
  by_cases e : a = b
  · rw [e]
  rw [ite_eq_right e,ite_eq_right (Ne.symm e)]
  ring

include g

theorem row (a : A × A) :
    (∑ b, pairs f p a b) = ((n+1:ℕ):ℝ)*H a.1 a.2*n := by
  unfold pairs
  rw [sum_comm,← single g, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum,sum_sub_distrib,degree]
  simp

theorem absent {a : A × A} (h : H a.1 a.2 = 0) (b : A × A) :
    pairs f p a b = 0 := by
  refine sum_eq_zero fun x _ => ?_
  have t := single_le_sum (f:=fun y => p y * counts f a y)
    (fun y _ => mul_nonneg (g.pos y).le (site_count_nonneg _ _ _)) (mem_univ x)
  rw [single g,h,mul_zero] at t
  rw [le_antisymm t (mul_nonneg (g.pos x).le (site_count_nonneg _ _ _)),zero_mul]

end Response.Regular.Slot
