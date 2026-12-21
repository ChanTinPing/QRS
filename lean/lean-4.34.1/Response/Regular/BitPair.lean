module

public import Response.Regular.Void
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C D : Type*} [DecidableEq C] [Fintype D] [DecidableEq D]

theorem bit_missing_bound {S : Finset C} (π : D → C) (p : D → ℝ)
    {d b : ℝ} (hd : 0 ≤ d) (lm : ∀ i ∈ S, b ≤ ∑ a, if π a = i then p a else 0)
    (I : Finset C) :
    (∑ w : D → Bool, if I ⊆ bitMissing S π w then voidLaw d p w else 0) ≤
      exp (-d*b)^I.card := by
  by_cases hi : I ⊆ S
  · simp_rw [bitMissing_iff π hi]
    rw [void_exact d p (fun a => π a ∈ I), ← exp_natCast_mul]
    apply exp_le_exp.mpr
    have cost : (I.card:ℝ)*b ≤ ∑ a, if π a ∈ I then p a else 0 := by
      have l := Finset.sum_le_sum (s := I) fun i h => lm i (hi h)
      rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at l
      simpa using l
    exact (mul_le_mul_of_nonpos_left cost (neg_nonpos.mpr hd)).trans_eq (by ring)
  · have no (w : D → Bool) : ¬ I ⊆ bitMissing S π w :=
      fun h => hi (h.trans (Finset.filter_subset _ _))
    simp only [no,ite_false,Finset.sum_const_zero]
    positivity

theorem bit_pair_exact (π σ : D → C) (p : D → ℝ) (norm : ∑ a, p a = 1)
    {S T I J : Finset C} (hi : I ⊆ S) (hj : J ⊆ T) (d : ℝ) :
    (∑ w : D → Bool, if I ⊆ bitMissing S π w then
      (if J ⊆ bitMissing T σ w then voidLaw d p w else 0) else 0) =
      exp (-d*(1-avoidPair π σ p I J)) := by
  have h : 1 - avoidPair π σ p I J =
      ∑ a, if π a ∈ I ∨ σ a ∈ J then p a else 0 := by
    unfold avoidPair
    rw [← norm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by split <;> simp
  rw [h, ← void_exact d p (fun a => π a ∈ I ∨ σ a ∈ J)]
  apply Finset.sum_congr rfl
  intro w _
  simp only [bitMissing_iff π hi, bitMissing_iff σ hj,or_imp,forall_and,ite_and]

end Response.Regular
