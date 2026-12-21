module

public import Response.Regular.Hellinger
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {I : Type*} [Fintype I]

/-- Hellinger control only needs a cap on the specified bins. The
uncontrolled bins can include the wildcard. -/
theorem restricted_squares (S : Finset I) {g w P : I → ℝ} {e D U : ℝ}
    (ng : ∀ i, 0 ≤ g i) (nw : ∀ i, 0 ≤ w i) (hu : 0 ≤ U)
    (cg : ∀ i ∈ S, g i ≤ U) (cw : ∀ i ∈ S, w i ≤ U)
    (dist : distSq g w ≤ 64*e) (ref : (∑ i, (w i-P i)^2) ≤ 73728*D) :
    (∑ i ∈ S, (g i-P i)^2) ≤ 512*U*e + 147456*D := by
  have v (i) (hi : i ∈ S) :
      (g i-P i)^2 ≤ 8*U*(√(g i)-√(w i))^2 + 2*(w i-P i)^2 := by
    have h : (√(g i)+√(w i))^2 ≤ 4*U := by
      nlinarith [sq_sqrt (ng i),sq_sqrt (nw i),sq_nonneg (√(g i)-√(w i)),cg i hi,cw i hi]
    have l := mul_le_mul_of_nonneg_right h (sq_nonneg (√(g i)-√(w i)))
    rw [← mul_pow,← sq_sub_sq,sq_sqrt (ng i),sq_sqrt (nw i)] at l
    nlinarith only [l,sq_nonneg ((g i-w i)-(w i-P i))]
  refine (Finset.sum_le_sum v).trans ?_
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun _ _ _ => by positivity)) ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  unfold distSq at dist
  linarith only [mul_le_mul_of_nonneg_left dist hu,ref]

theorem dist_column {B : Type*} [Fintype B] (g w : I × B → ℝ)
    (ng : ∀ i, 0 ≤ g i) (nw : ∀ i, 0 ≤ w i) :
    distSq (fun j => ∑ i, g (i,j)) (fun j => ∑ i, w (i,j)) ≤ distSq g w := by
  unfold distSq
  rw [Fintype.sum_prod_type,Finset.sum_comm (f := fun i j => (√(g (i,j))-√(w (i,j)))^2)]
  exact Finset.sum_le_sum fun j _ => hellinger_total (fun i => g (i,j)) (fun i => w (i,j))
    (fun _ => ng _) (fun _ => nw _)

end Response.Regular
