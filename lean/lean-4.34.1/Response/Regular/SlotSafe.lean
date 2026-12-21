module

public import Response.Regular.SlotFlagDet
public import Response.Regular.SlotDouble
@[expose] public section

open Real Finset Matrix
open scoped Matrix Kronecker
noncomputable section
namespace Response.Regular.Slot
variable {J : Type} [Fintype J] [DecidableEq J]

theorem scale_bound {x s n : ℝ} (h : n*x < 1) (hs : s ∈ Set.Icc (0:ℝ) n) :
    0 < 1-s*x := by
  apply sub_pos.mpr
  rcases le_total 0 x with e|e
  · exact (mul_le_mul_of_nonneg_right hs.2 e).trans_lt h
  exact (mul_nonpos_of_nonneg_of_nonpos hs.1 e).trans_lt zero_lt_one

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {r : ℝ}
    {x : Labels C → ℝ} (F : Flag (reduced C n r) x)

include F

theorem flag_positive (lin : ∀ i, n*x i < 1) (sq : ∀ i j, |n*x i*x j| < 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) n) :
    0 < firstDet C n r s ∧ 0 < squareDet C n r s := by
  rw [firstDet,squareDet,F.det,F.pair,pairDet]
  refine ⟨prod_pos fun i _ => scale_bound (lin i) hs,prod_pos fun i _ => prod_pos fun j _ => ?_⟩
  rw [mul_assoc]
  exact scale_bound (by rw [← mul_assoc]; exact (le_abs_self _).trans_lt (sq i j)) hs

theorem safe_of_flag (lin : ∀ i, n*x i < 1) (sq : ∀ i j, |n*x i*x j| < 1) :
    safe C n r := by
  intro s hs
  have t := flag_positive F lin sq hs
  exact ⟨t.1.ne',t.2.ne'⟩

end Response.Regular.Slot
