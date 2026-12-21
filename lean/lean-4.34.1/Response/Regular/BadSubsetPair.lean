module

public import Response.Regular.OmitSubsets
public import Response.Regular.ExpPinTail
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {A D : Type*} [DecidableEq A] [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem avoidance_antitone (proj σ : D → A) (p : D → ℝ) (np : ∀ i, 0 ≤ p i)
    {d : ℝ} (hd : 0 ≤ d) {I J K L : Finset A} (ik : I ⊆ K) (jl : J ⊆ L) :
    exp (-d*(1-avoidPair proj σ p K L)) ≤ exp (-d*(1-avoidPair proj σ p I J)) := by
  refine exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_sub_left ?_ _) (neg_nonpos.mpr hd))
  refine Finset.sum_le_sum fun x _ => ?_
  split
  next => split <;> first | exact le_rfl | exact np _
  next h =>
    have e : ¬(proj x ∈ I ∨ σ x ∈ J) := fun m => h (m.imp (fun u => ik u) (fun u => jl u))
    rw [ite_eq_right e]

theorem bad_subset_pair (S T B C : Finset A) (f : Finset A → Finset A → ℝ)
    {M : ℝ} (hm : 0 ≤ M)
    (nf : ∀ I J, 0 ≤ f I J)
    (m : ∀ I J K L, I ⊆ K → J ⊆ L → f K L ≤ f I J) :
    (∑ I ∈ S.powerset, ∑ J ∈ T.powerset, M^(I.card+J.card)*f I J) ≤
      (1+M)^(B.card+C.card) * ∑ I ∈ (S \ B).powerset, ∑ J ∈ (T \ C).powerset,
        M^(I.card+J.card)*f I J := by
  let F := fun I => ∑ J ∈ T.powerset, M^J.card*f I J
  have n (I) : 0 ≤ F I := Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hm _) (nf _ _)
  have l (I K) (h : I ⊆ K) : F K ≤ F I :=
    Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left
      (m I J K J h (Finset.Subset.refl _)) (pow_nonneg hm _)
  simp only [pow_add,mul_assoc,← Finset.mul_sum]
  refine (omit_subsets S B F hm n l).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [mul_left_comm ((1+M)^C.card)]
  exact mul_le_mul_of_nonneg_left (omit_subsets T C (f I) hm (nf I)
    (fun J L h => m I J I L (Finset.Subset.refl _) h)) (pow_nonneg hm _)

end Response.Regular
