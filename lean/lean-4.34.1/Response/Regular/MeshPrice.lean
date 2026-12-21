module

public import Response.Regular.MeshStock
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot
open scoped Matrix Classical
noncomputable section
namespace Response.Regular.Mesh
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

theorem price {p : X → ℝ} (pos : ∀ i, 0 < p i) :
    (∏ x, √(2*π)*√(p x))^2 = (2*π)^Fintype.card X * ∏ x, p x := by
  rw [← prod_pow,← card_univ,← prod_const,← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (pos x).le]

theorem prefactor_pos (n : ℕ) (H : A → A → ℝ) (pos : ∀ x, 0 < p x) :
    0 < prefactor (n+1) p H := by
  unfold prefactor
  have t : 0 < (∏ x, √(2*π)*√(p x)) := prod_pos fun x _ => by have := pos x; positivity
  refine mul_pos (by positivity) (prod_pos fun b hb => ?_)
  have := (mem_filter.mp hb).2.2
  positivity

theorem normalized (n : ℕ) (H : A → A → ℝ) (pos : ∀ x, 0 < p x)
    (size : Fintype.card X = r + (active H).card + 1) :
    (prefactor (n+1) p H)^2 * (√(2*π)^r)^2 * (∏ x, p x) = stock H (n+1) := by
  rw [prefactor,mul_pow,div_pow,sq_sqrt (by positivity),stock_product,price pos,
    size,pow_succ,pow_add,← pow_mul,Nat.mul_comm, pow_mul,sq_sqrt (by positivity)]
  have t : 0 < ∏ x, p x := prod_pos fun x _ => pos x
  field_simp

end Response.Regular.Mesh
