module

public import Response.Regular.MaskedBase
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

def allFlags (w : Bool → Bool → ℝ) :=
  |w false false|+|w false true|+|w true false|+|w true true|

theorem mixed_bound (w : Bool → Bool → ℝ) (s t : Bool) :
    |mixedDifference w s t| ≤ allFlags w := by
  have n := abs_nonneg (w false false)
  have u := abs_nonneg (w false true)
  have v := abs_nonneg (w true false)
  have h := abs_nonneg (w true true)
  cases s <;> cases t <;> simp only [mixedDifference,pinDifference,allFlags,↓reduceIte,Bool.false_eq_true]
  all_goals linarith only [n,u,v,h,abs_sub (w false true) (w false false), abs_sub (w true false) (w false false),abs_sub (w true true) (w false true), abs_sub (w true true-w false true) (w true false-w false false)]

theorem letter_union (I : Finset (Option C)) (c : Labels C → Option C) (f : Labels C → ℝ)
    {K : ℝ} (h : ∀ i ∈ I, (∑ b ∈ coordLine c i, f b) ≤ K) :
    (∑ b, if c b ∈ I then f b else 0) ≤ I.card*K := by
  have a := Finset.sum_le_sum h
  simp only [coordLine,Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at a
  rw [Finset.sum_comm] at a
  simpa using a

theorem active_bound (I J : Finset (Option C)) (f : Labels C → Bool → Bool → ℝ)
    {K : ℝ} (h : ∀ s t, (∀ i ∈ I, ∑ j, |f (i,j) s t| ≤ K) ∧
      (∀ j ∈ J, ∑ i, |f (i,j) s t| ≤ K)) :
    activeSite Prod.fst Prod.snd I J f ≤ ((I.card+J.card:ℕ):ℝ)*(4*K) := by
  let w := fun b => allFlags (f b)
  have x (i) (hi : i ∈ I) : (∑ b ∈ coordLine Prod.fst i, w b) ≤ 4*K := by
    rw [(coord_lines _ _).1]
    simp only [w,allFlags,Finset.sum_add_distrib]
    linarith only [(h false false).1 i hi,(h false true).1 i hi,
      (h true false).1 i hi,(h true true).1 i hi]
  have y (j) (hj : j ∈ J) : (∑ b ∈ coordLine Prod.snd j, w b) ≤ 4*K := by
    rw [(coord_lines _ _).2]
    simp only [w,allFlags,Finset.sum_add_distrib]
    linarith only [(h false false).2 j hj,(h false true).2 j hj,
      (h true false).2 j hj,(h true true).2 j hj]
  rw [Nat.cast_add,add_mul]
  refine le_trans ?_ (add_le_add (letter_union I Prod.fst w x) (letter_union J Prod.snd w y))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  have g : |stampMass Prod.fst Prod.snd I J f b| ≤ w b := mixed_bound _ _ _
  have n : 0 ≤ w b := (abs_nonneg _).trans g
  split_ifs <;> first | linarith only [n,g] | tauto

end Response.Regular
