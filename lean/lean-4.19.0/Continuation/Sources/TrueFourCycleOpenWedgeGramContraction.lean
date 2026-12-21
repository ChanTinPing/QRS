module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
@[expose] public section

/-! Exact fourth-label contraction of the grouped signed adjacent
kernel. Distinctness subtracts the single anchor term from the Gram. -/
namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

def openWedgeDistinctFourth {V : Type*} [Fintype V] [DecidableEq V]
    (B : V→V→ℝ) (v a c : V) : ℝ :=
  ∑ d ∈ ((Finset.univ.erase v).erase a).erase c,B c d*B d a

theorem open_wedge_distinct_fourth_eq_gram {V : Type*} [Fintype V] [DecidableEq V]
    (B : V→V→ℝ) (hDiag : ∀ x,B x x=0)
    (v a c : V) (hvA : v≠a) (hvC : v≠c) (haC : a≠c) :
    openWedgeDistinctFourth B v a c=(∑ d,B c d*B d a)-B c v*B v a := by
  unfold openWedgeDistinctFourth
  have hC : c∈(Finset.univ.erase v).erase a := by simp [hvC.symm,haC.symm]
  have hA : a∈Finset.univ.erase v := by simp [hvA.symm]
  rw [Finset.sum_erase_eq_sub hC,Finset.sum_erase_eq_sub hA,
    Finset.sum_erase_eq_sub (Finset.mem_univ v)]
  simp only [hDiag,zero_mul,mul_zero,sub_zero]

theorem open_wedge_grouped_signed_gram_bound
    {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (B : V→V→ℝ) (hDiag : ∀ x,B x x=0)
    (v a c : I→V) (hvA : ∀ i,v i≠a i) (hvC : ∀ i,v i≠c i) (haC : ∀ i,a i≠c i)
    (J : I→ℝ) (ρ τ : ℝ)
    (hGram : ∀ i,|(∑ d,B (c i) d*B d (a i))|≤ρ)
    (hAnchor : ∀ i,|B (c i) (v i)*B (v i) (a i)|≤τ) :
    |∑ i,J i*openWedgeDistinctFourth B (v i) (a i) (c i)|≤
      (ρ+τ)*∑ i,|J i| := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,open_wedge_distinct_fourth_eq_gram B hDiag (v i) (a i) (c i) (hvA i) (hvC i) (haC i)]
  rw [mul_comm (ρ+τ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add (hGram i) (hAnchor i))

end
end JSP960.TrueFourCycle
