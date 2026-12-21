module

public import CodegreeMomentAssembly
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter Asymptotics JSP960.CodegreeMomentAssembly
open scoped BigOperators Topology

noncomputable def fullWeight {X : Type*} [DecidableEq X] (D : OutcomeLaw X) (x : X) : ℝ :=
  if x∈D.outcomes then D.weight x else 0

theorem fullWeight_nonneg {X : Type*} [DecidableEq X] (D : OutcomeLaw X) (x : X) : 0≤fullWeight D x := by
  unfold fullWeight
  split
  · exact D.weight_nonneg _ ‹_›
  · exact le_rfl

theorem fullWeight_total {X : Type*} [Fintype X] [DecidableEq X] (D : OutcomeLaw X) :
    ∑ x,fullWeight D x=1 := by
  calc
    _ = ∑ x∈D.outcomes,fullWeight D x := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (by intro x _ hx; simp [fullWeight,hx])
    _ = ∑ x∈D.outcomes,D.weight x := Finset.sum_congr rfl (by intro x hx; simp [fullWeight,hx])
    _ = _ := D.total

theorem prob_eq_fullWeight {X : Type*} [Fintype X] [DecidableEq X] (D : OutcomeLaw X) (P : X→Bool) :
    prob D P=∑ x,fullWeight D x*bit (P x) := by
  calc
    _ = ∑ x∈D.outcomes,fullWeight D x*bit (P x) :=
      Finset.sum_congr rfl (by intro x hx; simp [fullWeight,hx])
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (by intro x _ hx; simp [fullWeight,hx])

noncomputable def finiteTV {X : Type*} [Fintype X] [DecidableEq X] (P Q : OutcomeLaw X) : ℝ :=
  (∑ x, |fullWeight P x-fullWeight Q x|)/2

noncomputable def overlapProb {X : Type*} [Fintype X] [DecidableEq X] (P Q : OutcomeLaw X)
    (E : X→Bool) : ℝ :=
  ∑ x, min (fullWeight P x) (fullWeight Q x)*bit (E x)

theorem finiteTV_eq_one_sub_overlap {X : Type*} [Fintype X] [DecidableEq X] (P Q : OutcomeLaw X) :
    finiteTV P Q=1-overlapProb P Q (fun _ => true) := by
  have h (a b : ℝ) : |a-b|=a+b-2*min a b := by
    rcases le_total a b with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]
      ring
  unfold finiteTV overlapProb
  simp_rw [h]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,fullWeight_total,fullWeight_total]
  simp only [bit,ite_true,mul_one]
  ring

theorem finiteTV_nonneg {X : Type*} [Fintype X] [DecidableEq X] (P Q : OutcomeLaw X) :
    0≤finiteTV P Q := by unfold finiteTV; positivity

theorem finiteTV_le_one {X : Type*} [Fintype X] [DecidableEq X] (P Q : OutcomeLaw X) :
    finiteTV P Q≤1 := by
  rw [finiteTV_eq_one_sub_overlap]
  refine sub_le_self _ (Finset.sum_nonneg fun x _ => mul_nonneg
    (le_min (fullWeight_nonneg _ _) (fullWeight_nonneg _ _)) ?_)
  simp [bit]

theorem prob_le_TV_add_overlap {X : Type*} [Fintype X] [DecidableEq X] (P Q : OutcomeLaw X)
    (E : X→Bool) : prob P E≤finiteTV P Q+overlapProb P Q E := by
  rw [prob_eq_fullWeight,finiteTV_eq_one_sub_overlap]
  have h := Finset.sum_le_sum (s:=(Finset.univ : Finset X)) (fun x _ =>
    show fullWeight P x*bit (E x)-min (fullWeight P x) (fullWeight Q x)*bit (E x)≤
        fullWeight P x-min (fullWeight P x) (fullWeight Q x) from by
      rw [←sub_mul]
      have h0 : 0≤fullWeight P x-min (fullWeight P x) (fullWeight Q x) :=
        sub_nonneg.mpr (min_le_left _ _)
      cases hx : E x <;> simp [bit,hx,h0])
  unfold overlapProb
  simp only [bit,ite_true,mul_one] at *
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,fullWeight_total] at h
  linarith only [h]

theorem overlap_nonneg {X : Type*} [Fintype X] [DecidableEq X] (P Q : OutcomeLaw X)
    (E : X→Bool) : 0≤overlapProb P Q E := by
  refine Finset.sum_nonneg fun x _ => mul_nonneg
    (le_min (fullWeight_nonneg _ _) (fullWeight_nonneg _ _)) ?_
  cases E x <;> simp only [bit,ite_true,Bool.false_eq_true,ite_false,zero_le_one,le_refl]

theorem tendsto_TV_one_of_overlap_event
    {X : ℕ→Type*} [∀ n,Fintype (X n)] [∀ n,DecidableEq (X n)]
    (P Q : ∀ n, OutcomeLaw (X n)) (E : ∀ n,X n→Bool)
    (hTrue : Tendsto (fun n => prob (P n) (E n)) atTop (𝓝 1))
    (hOverlap : Tendsto (fun n => overlapProb (P n) (Q n) (E n)) atTop (𝓝 0)) :
    Tendsto (fun n => finiteTV (P n) (Q n)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n => prob (P n) (E n)-overlapProb (P n) (Q n) (E n)) atTop (𝓝 1) by
      simpa using hTrue.sub hOverlap) tendsto_const_nhds
  · exact Eventually.of_forall (fun n => sub_le_iff_le_add.mpr (prob_le_TV_add_overlap _ _ _))
  · exact Eventually.of_forall (fun n => finiteTV_le_one _ _)

end JSP960.BookPrivateCavity.SameM

