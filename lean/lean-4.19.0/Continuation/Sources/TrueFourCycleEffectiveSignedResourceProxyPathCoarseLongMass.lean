module

public import TrueFourCycleEffectiveUnrestrictedWalkConvolution
public import TrueFourCycleEffectiveSignedResourceProxyPathPositiveRows
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- No endpoint flattening is required before the positive log-square
discard: use the coarse sum over all destinations with the genuine
physical normalized row cap of the base word. This lemma is not the
N·D saving used on the retained main phase. -/
theorem effective_proxy_coarse_open_word_mass {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) {R : ℝ} (hN : ∀ i j,0≤A i j)
    (hRow : ∀ i,∑ j,A i j≤R) (k : ℕ) (u : I) :
    (∑ x : Fin k→I,∏ j : Fin k,effectiveWalkStep (fun _=>A) u x j 0)≤R^k := by
  have hR : 0≤R := (sum_nonneg (fun j _=>hN u j)).trans (hRow u)
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    let F (x : Fin (k+1)→I) := ∏ j : Fin (k+1),effectiveWalkStep (fun _=>A) u x j 0
    change (∑ x,F x)≤_
    calc
      _ = ∑ z : I,∑ xs : Fin k→I,F (Fin.cons z xs) := by
        calc
          _ = ∑ p : I×(Fin k→I), F ((Fin.consEquiv (fun _ : Fin (k+1)=>I)) p) :=
            ((Fin.consEquiv (fun _ : Fin (k+1)=>I)).sum_comp F).symm
          _ = _ := Fintype.sum_prod_type _
      _ = ∑ z,A u z*(∑ xs : Fin k→I,
          ∏ j : Fin k,effectiveWalkStep (fun _=>A) z xs j 0) := by
        apply sum_congr rfl
        intro z _
        rw [mul_sum]
        apply sum_congr rfl
        intro xs _
        unfold F
        rw [Fin.prod_univ_succ,effective_walk_step_cons_zero]
        simp_rw [effective_walk_step_cons_succ]
      _ ≤ ∑ z,A u z*R^k := sum_le_sum (fun z _=>mul_le_mul_of_nonneg_left (ih z) (hN u z))
      _ ≤ _ := by
        rw [←sum_mul,pow_succ']
        exact mul_le_mul_of_nonneg_right (hRow u) (pow_nonneg hR k)

theorem effective_proxy_coarse_pruned_word_mass
    (A : Matrix I I ℝ) {R C : ℝ} (hC : 0≤C)
    (hN : ∀ i j,0≤A i j) (hRow : ∀ i,∑ j,A i j≤R) (k : ℕ)
    (ok : I→(Fin k→I)→Prop) (m : I→(Fin k→I)→ℝ)
    (hM : ∀ i x,ok i x→
      |m i x|≤C*∏ j : Fin k,effectiveWalkStep (fun _=>A) i x j 0) :
    (∑ i,∑ x : Fin k→I,if ok i x then |m i x| else 0)≤
      (Fintype.card I:ℝ)*C*R^k := by
  calc
    _ ≤ ∑ i : I, C*(∑ x : Fin k→I,∏ j : Fin k,
        effectiveWalkStep (fun _=>A) i x j 0) := by
      apply sum_le_sum
      intro i _
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      by_cases h : ok i x
      · simpa only [ite_eq_left h] using hM i x h
      · rw [ite_eq_right h]
        apply mul_nonneg hC
        apply prod_nonneg
        intro j _
        unfold effectiveWalkStep
        exact hN _ _
    _ ≤ ∑ _ : I,C*R^k := sum_le_sum fun i _=>
      mul_le_mul_of_nonneg_left (effective_proxy_coarse_open_word_mass A hN hRow k i) hC
    _ = _ := by simp [mul_assoc]

#print axioms effective_proxy_coarse_pruned_word_mass
end
end JSP960.TrueFourCycle
