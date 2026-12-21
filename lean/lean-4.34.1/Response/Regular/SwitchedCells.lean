module

public import Response.Regular.SwitchLines
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p : ℝ}

def cellPrice (p : ℝ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (I J : Finset (Option C)) := 4 * ∑ k : Bool × Bool,
      selectedCells I J (rowShift p T (mask a k))

theorem switched_cells (hp : 0 < p) (hl : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (T : Labels C → Labels C → ℝ) (a : Labels C)
    (I J : Finset (Option C)) (s t : Bool) :
    selectedCells I J (deltaFlag (slotShift p T a) s t) ≤ cellPrice p T a I J := by
  unfold selectedCells cellPrice
  unfold selectedCells
  rw [Finset.sum_comm (s := Finset.univ),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm (s := Finset.univ),Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (abs_mixed _ _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  obtain ⟨u,v⟩ := masked_base hp hl small a (i,j) k.1 k.2
  have m := (masked_base hp hl small (mask a k) (i,j) false false).1
  change |letterBase p a (i,j) * (T (mask a k) (i,j)-1)| ≤ 4 *
    |letterBase p (mask a k) (i,j) * (T (mask a k) (i,j)-1)|
  rw [abs_mul,abs_mul,abs_of_nonneg u,abs_of_nonneg m,← mul_assoc]
  exact mul_le_mul_of_nonneg_right v (abs_nonneg _)

end Response.Regular
