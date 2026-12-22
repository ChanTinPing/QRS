module

public import CriticalQueryVisiblePathLift
public import CriticalQueryPoissonWindowAddition
@[expose] public section

/-!
# Independent finite fields with unequal block sizes
These factorization identities are exact. They account for correlations
inside each true hypergeometric batch only in its comparison with the
independent *site* vector, before grouping sites by their output colors.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

def piLaw (P : I→FiniteLaw X) : FiniteLaw (I→X) where
  mass x := ∏ i, (P i).mass (x i)
  nonneg x := prod_nonneg fun i _ => (P i).nonneg (x i)
  total := by
    rw [← Fintype.piFinset_univ, sum_prod_piFinset]
    simp [(fun i => (P i).total)]

theorem mass_piMap [DecidableEq Y] (P : I→FiniteLaw X) (f : I→X→Y) (y : I→Y) :
    (mapLaw (piLaw P) (fun x i => f i (x i))).mass y =
      (piLaw (fun i => mapLaw (P i) (f i))).mass y := by
  classical
  change (∑ x : I→X, if (fun i => f i (x i))=y
    then ∏ i, (P i).mass (x i) else 0) =
      ∏ i, ∑ x : X, if f i x=y i then (P i).mass x else 0
  let g := fun i x => if f i x=y i then (P i).mass x else 0
  have he (x : I→X) :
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
  change (∑ x : I→X, ∏ i, g i (x i)) = ∏ i, ∑ x : X, g i x
  rw [← Fintype.piFinset_univ,sum_prod_piFinset]

omit [Fintype I] [Fintype Y] in
theorem sqrt_finset_prod (F : Finset I) (f : I→ℝ) (h : ∀ i∈F, 0≤f i) :
    √(∏ i ∈ F, f i) = ∏ i ∈ F, √(f i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [prod_insert hi,prod_insert hi,Real.sqrt_mul (h i (mem_insert_self _ _)),
      ih (fun j hj => h j (mem_insert_of_mem hj))]

omit [Fintype Y] in
theorem pi_aff (p q : I→FiniteLaw X) : aff (piLaw p) (piLaw q) = ∏ i, aff (p i) (q i) := by
  unfold aff
  change (∑ x : I→X, √(∏ i, (p i).mass (x i)) * √(∏ i, (q i).mass (x i))) = _
  have he (x : I→X) : √(∏ i, (p i).mass (x i)) * √(∏ i, (q i).mass (x i)) =
      ∏ i, √((p i).mass (x i)) * √((q i).mass (x i)) := by
    rw [sqrt_finset_prod _ _ (fun i _ => (p i).nonneg (x i)),
      sqrt_finset_prod _ _ (fun i _ => (q i).nonneg (x i)),prod_mul_distrib]
  simp_rw [he]
  let g : I→X→ℝ := fun i x => √((p i).mass x)*√((q i).mass x)
  change (∑ x : I→X, ∏ i, g i (x i)) = ∏ i, ∑ y, g i y
  rw [← Fintype.piFinset_univ,sum_prod_piFinset]

omit [Fintype I] [Fintype X] [Fintype Y] in
theorem one_sub_prod_le (F : Finset I) (v : I→ℝ) (h : ∀ i∈F, 0≤v i ∧ v i≤1) :
    1-(∏ i ∈ F, v i) ≤ ∑ i ∈ F, (1-v i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have hp := h i (mem_insert_self _ _)
    have hh := ih (fun j hj => h j (mem_insert_of_mem hj))
    have hz : 0 ≤ 1-∏ j ∈ F,v j := sub_nonneg.mpr
      (prod_le_one₀ (fun j hj => (h j (mem_insert_of_mem hj)).1)
        (fun j hj => (h j (mem_insert_of_mem hj)).2))
    have hf := mul_le_mul_of_nonneg_right hp.2 hz
    nlinarith

omit [Fintype Y] in
theorem pi_hsq_le (p q : I→FiniteLaw X) : hsq (piLaw p) (piLaw q) ≤ ∑ i, hsq (p i) (q i) := by
  rw [hsq_aff,pi_aff]
  simp_rw [hsq_aff]
  have h := one_sub_prod_le (univ : Finset I) (fun i => aff (p i) (q i)) (fun i _ =>
    ⟨sum_nonneg (fun _ _ => by positivity),aff_le_one _ _⟩)
  have hs : (∑ i, (2-2*aff (p i) (q i))) = 2*(∑ i, (1-aff (p i) (q i))) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hs]
  linarith

#print axioms mass_piMap
#print axioms pi_hsq_le
end
end JSP960.CriticalQuery.Predictable
