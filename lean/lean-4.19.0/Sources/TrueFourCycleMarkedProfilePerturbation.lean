module

public import TrueFourCycleEffectivePathSectors
@[expose] public section

/-! Relative replacement of off-core cavity profiles is performed on
each positive monomial before taking its already grouped signed sum.
A repeated physical coordinate means a *single* maximal-deadline
factor in these products. -/
namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

theorem marked_profile_product_change
    {I : Type*} (S : Finset I) (x y : I → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hy : ∀ i ∈ S, 0 ≤ y i)
    (hxy : ∀ i ∈ S, |x i-y i| ≤ δ*y i) :
    |(∏ i ∈ S,x i)-(∏ i ∈ S,y i)| ≤
      ((1+δ)^S.card-1)*(∏ i ∈ S,y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have eyi := hy i (Finset.mem_insert_self _ _)
    have ed := hxy i (Finset.mem_insert_self _ _)
    have hS := ih (fun j hj => hy j (Finset.mem_insert_of_mem hj))
      (fun j hj => hxy j (Finset.mem_insert_of_mem hj))
    have hP : 0 ≤ ∏ j ∈ S,y j :=
      Finset.prod_nonneg (fun j hj => hy j (Finset.mem_insert_of_mem hj))
    have hXi : |x i| ≤ (1+δ)*y i := by
      rw [show x i = (x i-y i)+y i by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg eyi]
      nlinarith only [ed]
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_not_mem hi]
    let X := ∏ j ∈ S,x j
    let Y := ∏ j ∈ S,y j
    change |x i*X-y i*Y| ≤ ((1+δ)^(S.card+1)-1)*(y i*Y)
    rw [show x i*X-y i*Y = x i*(X-Y)+(x i-y i)*Y by ring]
    calc
      _ ≤ |x i*(X-Y)| + |(x i-y i)*Y| := abs_add_le _ _
      _ = |x i| *|X-Y| + |x i-y i| *Y := by rw [abs_mul,abs_mul,abs_of_nonneg hP]
      _ ≤ ((1+δ)*y i)*(((1+δ)^S.card-1)*Y)+(δ*y i)*Y := by
        refine add_le_add (mul_le_mul hXi hS (abs_nonneg _) (by positivity)) ?_
        exact mul_le_mul_of_nonneg_right ed hP
      _ = _ := by rw [pow_succ]; ring

theorem marked_profile_signed_sum_change
    {I J : Type*} [Fintype J] (S : J → Finset I) (x y : J → I → ℝ)
    (a : J → ℝ) {δ C : ℝ} (hδ : 0 ≤ δ)
    (hy : ∀ j i, i ∈ S j → 0 ≤ y j i)
    (hxy : ∀ j i, i ∈ S j → |x j i-y j i| ≤ δ*y j i)
    (hC : ∀ j, ((1+δ)^(S j).card-1) ≤ C) :
    |(∑ j,a j*(∏ i ∈ S j,x j i))-(∑ j,a j*(∏ i ∈ S j,y j i))| ≤
      C*(∑ j, |a j| *(∏ i ∈ S j,y j i)) := by
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_sub,abs_mul]
  let P := ∏ i ∈ S j,y j i
  have hP : 0 ≤ P := Finset.prod_nonneg (hy j)
  have hb := (marked_profile_product_change (S j) (x j) (y j) hδ (hy j) (hxy j)).trans
    (mul_le_mul_of_nonneg_right (hC j) hP)
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq (by ring)

end
end JSP960.TrueFourCycle
