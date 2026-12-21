module

public import Response.Regular.FreeProduct
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Regular
variable {Ω W I A : Type} [DecidableEq W] [DecidableEq A] [Fintype W] [Fintype A]

theorem free_cost {c : W → A} {y : I → W} (inj : Function.Injective y)
    (s : Finset I) {Q : ℝ} (hq : 0 ≤ Q)
    (floor : ∀ i, exp 1 ≤ Q * colourSize c (c (y i))) :
    1 ≤ Q^s.card * freeProduct c y s := by
  have eq : Q^s.card = ∏ a, Q^(s.filter fun j => c (y j) = a).card := by
    simpa using (prod_fiberwise s (fun j => c (y j)) (fun _ => Q)).symm
  rw [eq,freeProduct,← prod_mul_distrib]
  refine one_le_prod₀ fun a _ => ?_
  let z := s.filter fun j => c (y j) = a
  change 1 ≤ Q^z.card * _
  rcases z.eq_empty_or_nonempty with h|⟨i,hi⟩
  · change 1 ≤ Q^z.card * ((colourSize c a).descFactorial z.card:ℝ)
    simp [h]
  have ne := (mem_filter.mp hi).2
  have size : z.card ≤ colourSize c a := by
    exact card_le_card_of_injOn y (fun j hj => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hj).2⟩) inj.injOn
  have l := floor i
  rw [ne] at l
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (falling_cost size) (pow_nonneg hq _))
  rw [← mul_pow,← mul_div_assoc]
  exact one_le_pow₀ ((one_le_div (exp_pos _)).mpr l)

theorem prescribed_pairs {t : Finset Ω} {μ : Ω → ℝ} {r : Ω → W → W} {c : W → A}
    (inv : SwitchInvariant t μ r c) (nn : ∀ ω ∈ t, 0 ≤ μ ω)
    {x y : I → W} (inj : Function.Injective y)
    (separate : ∀ i j, c (x i) ≠ c (y j))
    {Q : ℝ} (hq : 0 ≤ Q) (floor : ∀ i, exp 1 ≤ Q * colourSize c (c (y i))) (s : Finset I) :
    eventWeight t μ (fun ω => assigned x y s (r ω)) ≤ (∑ ω ∈ t, μ ω) * Q^s.card := by
  classical
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (weighted_exposure inv nn inj separate s) (pow_nonneg hq _))
  rw [mul_comm _ (Q^s.card),← mul_assoc]
  exact le_mul_of_one_le_left (sum_nonneg fun ω hω => by split <;> first | exact nn ω hω | exact le_rfl)
    (free_cost inj s hq floor)

end Response.Regular
