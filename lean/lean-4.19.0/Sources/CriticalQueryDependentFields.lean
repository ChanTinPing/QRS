module

public import CriticalQueryIndependentFields
@[expose] public section

/-!
# Dependent products permit each color to have its own finite tape length
These factorization identities are exact. They account for correlations
inside each true hypergeometric batch only in its comparison with the
independent *site* vector, before grouping sites by their output colors.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {I : Type*} {X Y : I → Type*}
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

def depPiLaw (P : ∀ i : I, FiniteLaw (X i)) : FiniteLaw (∀ i, X i) where
  mass x := ∏ i, (P i).mass (x i)
  nonneg x := prod_nonneg fun i _ => (P i).nonneg (x i)
  total := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum]
    simp [(fun i => (P i).total)]

theorem mass_depPiMap [∀ i, DecidableEq (Y i)] (P : ∀ i : I, FiniteLaw (X i)) (f : ∀ i, X i→Y i) (y : ∀ i, Y i) :
    (mapLaw (depPiLaw P) (fun x i => f i (x i))).mass y =
      (depPiLaw (fun i => mapLaw (P i) (f i))).mass y := by
  classical
  change (∑ x : ∀ i, X i, if (fun i => f i (x i))=y
    then ∏ i, (P i).mass (x i) else 0) =
      ∏ i, ∑ x : X i, if f i x=y i then (P i).mass x else 0
  let g := fun i x => if f i x=y i then (P i).mass x else 0
  have he (x : ∀ i, X i) :
      (if (fun i => f i (x i))=y then ∏ i, (P i).mass (x i) else 0) = ∏ i, g i (x i) := by
    by_cases h : (fun i => f i (x i))=y
    · rw [ite_eq_left h]
      exact prod_congr rfl fun i _ => by simp [g,congrFun h i]
    · rw [ite_eq_right h]
      obtain ⟨i,hi⟩ : ∃ i, f i (x i)≠y i := by
        by_contra! hn
        exact h (funext hn)
      exact (prod_eq_zero (mem_univ i) (by simp [g,hi])).symm
  simp_rw [he]
  change (∑ x : ∀ i, X i, ∏ i, g i (x i)) = ∏ i, ∑ x : X i, g i x
  rw [← Fintype.piFinset_univ,← prod_univ_sum]

omit [∀ i, Fintype (Y i)] in
theorem dep_pi_aff (p q : ∀ i : I, FiniteLaw (X i)) : aff (depPiLaw p) (depPiLaw q) = ∏ i, aff (p i) (q i) := by
  unfold aff
  change (∑ x : ∀ i, X i, √(∏ i, (p i).mass (x i)) * √(∏ i, (q i).mass (x i))) = _
  have he (x : ∀ i, X i) : √(∏ i, (p i).mass (x i)) * √(∏ i, (q i).mass (x i)) =
      ∏ i, √((p i).mass (x i)) * √((q i).mass (x i)) := by
    rw [sqrt_finset_prod _ _ (fun i _ => (p i).nonneg (x i)),
      sqrt_finset_prod _ _ (fun i _ => (q i).nonneg (x i)),prod_mul_distrib]
  simp_rw [he]
  let g : ∀ i, X i→ℝ := fun i x => √((p i).mass x)*√((q i).mass x)
  change (∑ x : ∀ i, X i, ∏ i, g i (x i)) = ∏ i, ∑ y, g i y
  rw [← Fintype.piFinset_univ,← prod_univ_sum]

omit [∀ i, Fintype (Y i)] in
theorem dep_pi_hsq_le (p q : ∀ i : I, FiniteLaw (X i)) : hsq (depPiLaw p) (depPiLaw q) ≤ ∑ i, hsq (p i) (q i) := by
  rw [hsq_aff,dep_pi_aff]
  simp_rw [hsq_aff]
  have h := one_sub_prod_le (univ : Finset I) (fun i => aff (p i) (q i)) (fun i _ =>
    ⟨sum_nonneg (fun _ _ => by positivity),aff_le_one _ _⟩)
  have hs : (∑ i, (2-2*aff (p i) (q i))) = 2*(∑ i, (1-aff (p i) (q i))) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hs]
  linarith

#print axioms mass_depPiMap
#print axioms dep_pi_hsq_le
end
end JSP960.CriticalQuery.Predictable
