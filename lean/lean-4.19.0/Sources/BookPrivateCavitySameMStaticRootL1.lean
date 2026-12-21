module

public import BookPrivateCavitySameMMaxCoupling
public import BookPrivateCavitySameMSeparation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter JSP960.CodegreeMomentAssembly
open scoped BigOperators Topology

variable {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R]

noncomputable def commonRootError (P Q : OutcomeLaw X) (e : R→X→ℝ) : ℝ :=
  ∑ r,∑ x,commonMass P Q x*|e r x|

/-- Root-averaged L1 is sufficient; no independence across the root pairs and no
lower bound on common mass is required. -/
theorem overlap_bad_of_root_L1 (P Q : OutcomeLaw X) (f : X→ℝ) (target η : ℝ) (hη : 0<η)
    (e : R→X→ℝ) (hPoint : ∀ x,|f x-target|≤∑ r,|e r x|) :
    overlapProb P Q (fun x=> !(within (X:=fun _ : ℕ=>X) (n:=0) f target η x)) ≤ commonRootError P Q e/η := by
  classical
  rw [le_div_iff₀ hη]
  unfold overlapProb commonRootError
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [←Finset.mul_sum]
  change (commonMass P Q x*bit (!(within (X:=fun _ : ℕ=>X) (n:=0) f target η x)))*η≤_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (le_min (fullWeight_nonneg _ _) (fullWeight_nonneg _ _))
  by_cases h : |f x-target|<η
  · simp [within,bit,h]
    exact Finset.sum_nonneg fun _ _=>abs_nonneg _
  · simp only [within,decide_eq_false_iff_not.mpr h,Bool.not_false,bit,ite_true,one_mul]
    exact (le_of_not_gt h).trans (hPoint x)

/-- Separate a root error into a signed contribution transferred from the true
marginal and a signed contribution estimated in the static marginal. -/
theorem commonRootError_mixed (P Q : OutcomeLaw X) (e a b : R→X→ℝ)
    (h : ∀ r x,|e r x|≤|a r x|+|b r x|) :
    commonRootError P Q e ≤
      (∑ r,∑ x,fullWeight P x*|a r x|)+(∑ r,∑ x,fullWeight Q x*|b r x|) := by
  unfold commonRootError
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  calc
    _ ≤ commonMass P Q x*(|a r x|+|b r x|) :=
      mul_le_mul_of_nonneg_left (h r x) (le_min (fullWeight_nonneg _ _) (fullWeight_nonneg _ _))
    _ = commonMass P Q x*|a r x|+commonMass P Q x*|b r x| := mul_add _ _ _
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))

end JSP960.BookPrivateCavity.SameM
