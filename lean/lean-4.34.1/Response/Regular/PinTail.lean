module

public import Response.Regular.Missing
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C D : Type*} [DecidableEq C] [Fintype D]

omit [DecidableEq C] in
theorem subset_pair_bound {A : ℝ} (ha : 0 ≤ A) (n : ℕ) (M N : Finset C) :
    (∑ I ∈ M.powerset, ∑ J ∈ N.powerset, weightTail A n I.card J.card) ≤
      weightTail (1+A) n M.card N.card := by
  by_cases h : 2*n ≤ M.card + N.card
  · calc
      _ ≤ ∑ I ∈ M.powerset, ∑ J ∈ N.powerset, A^I.card * A^J.card := by
        refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => ?_
        unfold weightTail
        split
        · rw [pow_add]
        · positivity
      _ = _ := by
        simp only [← Finset.mul_sum,← Finset.sum_mul,subset_poly,weightTail,ite_eq_left h,pow_add]
  · unfold weightTail
    rw [ite_eq_right h]
    apply le_of_eq
    refine Finset.sum_eq_zero fun I hI => Finset.sum_eq_zero fun J hJ => ?_
    exact ite_eq_right fun bad => h (bad.trans (Nat.add_le_add
      (Finset.card_le_card (Finset.mem_powerset.mp hI))
      (Finset.card_le_card (Finset.mem_powerset.mp hJ))))

theorem restrict_sum {M S : Finset C} (h : M ⊆ S) (f : Finset C → ℝ) :
    (∑ I ∈ S.powerset, if I ⊆ M then f I else 0) = ∑ I ∈ M.powerset, f I := by
  rw [← Finset.sum_filter]
  have eq : S.powerset.filter (fun I => I ⊆ M) = M.powerset := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right,fun hi => ⟨hi.trans h,hi⟩⟩
  rw [eq]

def avoidPair (π σ : D → C) (p : D → ℝ) (I J : Finset C) :=
  ∑ a, if π a ∈ I ∨ σ a ∈ J then 0 else p a

theorem joint_exact (π σ : D → C) (p : D → ℝ) {S T I J : Finset C}
    (hi : I ⊆ S) (hj : J ⊆ T) (d : ℕ) :
    (∑ w : Fin d → D, if I ⊆ missing S π w then
      (if J ⊆ missing T σ w then wordWeight p w else 0) else 0) =
    avoidPair π σ p I J ^ d := by
  classical
  have eq := Fintype.prod_sum (fun (_ : Fin d) (a : D) =>
    if π a ∈ I ∨ σ a ∈ J then (0:ℝ) else p a)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at eq
  unfold avoidPair
  rw [eq]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : ∃ i, π (w i) ∈ I ∨ σ (w i) ∈ J
  · obtain ⟨i,h⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])]
    cases h with
    | inl hh =>
      exact ite_eq_right fun (sub : I ⊆ missing S π w) => (Finset.mem_filter.mp (sub hh)).2 i rfl
    | inr hh =>
      have no : ¬ J ⊆ missing T σ w := fun sub => (Finset.mem_filter.mp (sub hh)).2 i rfl
      simp [no]
  · have iok : I ⊆ missing S π w := fun c hc => Finset.mem_filter.mpr
      ⟨hi hc, fun i e => h ⟨i,.inl (e.symm ▸ hc)⟩⟩
    have jok : J ⊆ missing T σ w := fun c hc => Finset.mem_filter.mpr
      ⟨hj hc, fun i e => h ⟨i,.inr (e.symm ▸ hc)⟩⟩
    rw [ite_eq_left iok,ite_eq_left jok]
    exact Finset.prod_congr rfl fun i _ => (ite_eq_right (fun bad => h ⟨i,bad⟩)).symm


/-- Full large-exclusion sum of Warning II (22), for arbitrary dependent
coordinates within a draw and independent draws across positions. -/
theorem pin_tail (π σ : D → C) (p : D → ℝ) (hp : ∀ a, 0 ≤ p a)
    (norm : ∑ a, p a = 1) {S T U : Finset C} (su : S ⊆ U) (tu : T ⊆ U)
    {b : ℝ} (lm : ∀ i ∈ S, b ≤ ∑ a, if π a = i then p a else 0)
    (ln : ∀ i ∈ T, b ≤ ∑ a, if σ a = i then p a else 0)
    {A z : ℝ} (ha : 0 ≤ A) (hz : 1 ≤ z) (n d : ℕ) :
    z^n * (∑ I ∈ S.powerset, ∑ J ∈ T.powerset,
      weightTail A n I.card J.card * (avoidPair π σ p I J)^d) ≤
      2 * exp (U.card * (z*(1+A)^2*exp (-(d:ℝ)*b))) := by
  classical
  refine le_trans ?_ (word_tail (d := d) π σ p hp norm su tu lm ln
    (show 1 ≤ 1 + A by linarith) hz n)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
  let f := fun (I J : Finset C) (w : Fin d → D) =>
    if I ⊆ missing S π w then (if J ⊆ missing T σ w then
      wordWeight p w * weightTail A n I.card J.card else 0) else 0
  calc
    _ = ∑ I ∈ S.powerset, ∑ J ∈ T.powerset, ∑ w : Fin d → D, f I J w := by
      refine Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun J hJ => ?_
      rw [← joint_exact π σ p (Finset.mem_powerset.mp hI)
        (Finset.mem_powerset.mp hJ),mul_comm,Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => by simp only [ite_mul,zero_mul,f]
    _ = ∑ w : Fin d → D, ∑ I ∈ S.powerset, ∑ J ∈ T.powerset, f I J w := by
      rw [Finset.sum_comm (s := Finset.univ)]
      exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro w _
      have sub : missing S π w ⊆ S := Finset.filter_subset _ _
      have sub' : missing T σ w ⊆ T := Finset.filter_subset _ _
      simp only [f, ← Finset.ite_sum_zero, restrict_sum sub, restrict_sum sub', ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (subset_pair_bound ha n _ _)
        (Finset.prod_nonneg fun i _ => hp (w i))

end Response.Regular
