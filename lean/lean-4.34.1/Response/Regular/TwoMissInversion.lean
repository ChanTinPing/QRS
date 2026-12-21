module

public import Response.Regular.PinTail
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
@[expose] public section

noncomputable section
namespace Response.Regular
variable {A : Type*} [DecidableEq A]

def twoMissSign (S : Finset A) :=
  (-1:ℝ)^S.card * ((S.card:ℝ)-1) + if S = ∅ then 1 else 0

theorem two_miss_inversion (S : Finset A) :
    (∑ T ∈ S.powerset, twoMissSign T) = if 2 ≤ S.card then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [twoMissSign]
  | @insert a S ha _ =>
    rw [Finset.sum_powerset_insert ha,← Finset.sum_add_distrib,Finset.card_insert_of_notMem ha]
    have e (T) (t : T ∈ S.powerset) :
        twoMissSign T + twoMissSign (insert a T) =
          (if T = ∅ then (1:ℝ) else 0) - (-1:ℝ)^T.card := by
      have h : a ∉ T := Finset.notMem_mono (Finset.mem_powerset.mp t) ha
      simp only [twoMissSign,Finset.card_insert_of_notMem h,pow_succ,Nat.cast_add,Nat.cast_one,
        Finset.insert_ne_empty,↓reduceIte]
      ring
    rw [Finset.sum_congr rfl e,Finset.sum_sub_distrib,Finset.sum_ite_eq',subset_poly]
    by_cases n : S.card = 0
    · simp [n]
    · have h : 2 ≤ S.card + 1 := by omega
      simp [h,zero_pow n]

theorem two_miss_on_word {ι : Type*} [Fintype ι] (S : Finset A) (x : ι → A) :
    (∑ T ∈ S.powerset, twoMissSign T * ∏ i, if x i ∈ T then (0:ℝ) else 1) =
      if 2 ≤ (S \ Finset.univ.image x).card then 1 else 0 := by
  rw [← two_miss_inversion,← restrict_sum (Finset.sdiff_subset (s:=S) (t:=Finset.univ.image x))]
  refine Finset.sum_congr rfl fun T h => ?_
  split
  next v =>
    have f (i) : x i ∉ T := fun e =>
      (Finset.mem_sdiff.mp (v e)).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    simp [f]
  next v =>
    obtain ⟨a,m,n⟩ := Finset.not_subset.mp v
    have l : a ∈ Finset.univ.image x := by
      by_contra b
      exact n (Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp h m,b⟩)
    obtain ⟨i,p,rfl⟩ := Finset.mem_image.mp l
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero p (ite_eq_left m)

end Response.Regular
