module

public import BookPrivateCavitySameMStaticMaskTransfer
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open JSP960.CodegreeMomentAssembly

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def commonMass (P Q : OutcomeLaw X) (x : X) : ℝ :=
  min (fullWeight P x) (fullWeight Q x)

noncomputable def remMass (P Q : OutcomeLaw X) (x : X) : ℝ :=
  fullWeight P x-commonMass P Q x

omit [Fintype X] in
theorem remMass_nonneg (P Q : OutcomeLaw X) (x : X) : 0≤remMass P Q x :=
  sub_nonneg.mpr (min_le_left _ _)

theorem remMass_total (P Q : OutcomeLaw X) :
    ∑ x,remMass P Q x=finiteTV P Q := by
  unfold remMass commonMass
  rw [Finset.sum_sub_distrib,fullWeight_total,finiteTV_eq_one_sub_overlap]
  unfold overlapProb
  simp [bit]

omit [Fintype X] in
theorem commonMass_symm (P Q : OutcomeLaw X) (x : X) : commonMass P Q x=commonMass Q P x := min_comm _ _

theorem finiteTV_symm (P Q : OutcomeLaw X) : finiteTV P Q=finiteTV Q P := by
  unfold finiteTV
  exact congrArg (· / 2) (Finset.sum_congr rfl (fun x _ => abs_sub_comm _ _))

omit [Fintype X] in
theorem remMass_disjoint (P Q : OutcomeLaw X) (x : X) : remMass P Q x*remMass Q P x=0 := by
  unfold remMass commonMass
  rcases le_total (fullWeight P x) (fullWeight Q x) with h|h
  · rw [min_eq_left h,sub_self,zero_mul]
  · rw [min_eq_left h,sub_self,mul_zero]

noncomputable def finiteMaxCoupling (P Q : OutcomeLaw X) (x y : X) : ℝ :=
  (if x=y then commonMass P Q x else 0)+remMass P Q x*remMass Q P y/finiteTV P Q

theorem finiteMaxCoupling_nonneg (P Q : OutcomeLaw X) (x y : X) :
    0≤finiteMaxCoupling P Q x y := by
  unfold finiteMaxCoupling
  have h : 0≤(if x=y then commonMass P Q x else 0) := by
    split
    · exact le_min (fullWeight_nonneg _ _) (fullWeight_nonneg _ _)
    · rfl
  exact add_nonneg h (div_nonneg (mul_nonneg (remMass_nonneg _ _ _) (remMass_nonneg _ _ _))
    (finiteTV_nonneg _ _))

theorem finiteMaxCoupling_diag (P Q : OutcomeLaw X) (x : X) :
    finiteMaxCoupling P Q x x=commonMass P Q x := by simp [finiteMaxCoupling,remMass_disjoint]

theorem finiteMaxCoupling_transpose (P Q : OutcomeLaw X) (x y : X) :
    finiteMaxCoupling P Q x y=finiteMaxCoupling Q P y x := by
  unfold finiteMaxCoupling
  rw [finiteTV_symm P Q,mul_comm (remMass P Q x)]
  by_cases h : x=y
  · subst y
    simp [commonMass_symm P Q]
  · simp [h,Ne.symm h]

theorem finiteMaxCoupling_left (P Q : OutcomeLaw X) (x : X) :
    ∑ y,finiteMaxCoupling P Q x y=fullWeight P x := by
  unfold finiteMaxCoupling
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ x),←Finset.sum_div,
    ←Finset.mul_sum,remMass_total Q P,←finiteTV_symm P Q]
  by_cases h0 : finiteTV P Q=0
  · rw [h0,mul_zero,zero_div,add_zero]
    have hsum := remMass_total P Q
    rw [h0] at hsum
    have h := Finset.single_le_sum (f:=remMass P Q) (s:=Finset.univ)
      (fun y _ => remMass_nonneg P Q y) (Finset.mem_univ x)
    rw [hsum] at h
    unfold remMass at h
    exact le_antisymm (min_le_left _ _) (sub_nonpos.mp h)
  · rw [mul_div_cancel_right₀ _ h0]
    unfold remMass
    ring

theorem finiteMaxCoupling_right (P Q : OutcomeLaw X) (y : X) :
    ∑ x,finiteMaxCoupling P Q x y=fullWeight Q y := by
  simp_rw [finiteMaxCoupling_transpose P Q]
  exact finiteMaxCoupling_left Q P y

theorem finiteMaxCoupling_common_event (P Q : OutcomeLaw X) (E : X→Bool) :
    (∑ x,finiteMaxCoupling P Q x x*bit (E x))=overlapProb P Q E := by
  simp_rw [finiteMaxCoupling_diag,commonMass,overlapProb]

theorem finiteMaxCoupling_good_mask_submeasure {M : Type*} [Fintype M]
    (P Q : OutcomeLaw X) (mMass : X→M→ℝ) (hm : ∀ x m,0≤mMass x m)
    (gate : X→M→Bool) :
    (∑ x,finiteMaxCoupling P Q x x*weightedTest (mMass x) (gate x))≤
      ∑ x,fullWeight Q x*weightedTest (mMass x) (gate x) := by
  refine Finset.sum_le_sum fun x _ => ?_
  rw [finiteMaxCoupling_diag]
  refine mul_le_mul_of_nonneg_right (min_le_right _ _) (Finset.sum_nonneg fun m _ => ?_)
  split <;> simp [hm]

end JSP960.BookPrivateCavity.SameM
