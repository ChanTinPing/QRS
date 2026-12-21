module

public import Response.Regular.BitPair
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C D : Type*} [DecidableEq C] [Fintype D] [DecidableEq D]

theorem exp_pin_tail (π σ : D → C) (p : D → ℝ) (hp : ∀ a, 0 ≤ p a)
    (norm : ∑ a, p a = 1) {S T U : Finset C} (su : S ⊆ U) (tu : T ⊆ U)
    {b : ℝ} (lm : ∀ i ∈ S, b ≤ ∑ a, if π a = i then p a else 0)
    (ln : ∀ i ∈ T, b ≤ ∑ a, if σ a = i then p a else 0)
    {A z : ℝ} (ha : 0 ≤ A) (hz : 1 ≤ z) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    z^n * (∑ I ∈ S.powerset, ∑ J ∈ T.powerset,
      weightTail A n I.card J.card * exp (-d*(1-avoidPair π σ p I J))) ≤
      2 * exp (U.card * (z*(1+A)^2*exp (-d*b))) := by
  have tail := missing_tail U (bitMissing S π) (bitMissing T σ) (voidLaw d p)
    (voidLaw_nonneg hd hp) (fun _ => (Finset.filter_subset _ _).trans su)
    (fun _ => (Finset.filter_subset _ _).trans tu)
    (show 1 ≤ 1+A by linarith) hz (exp_pos (-d*b)).le
    (fun I _ => bit_missing_bound π p hd lm I)
    (fun J _ => bit_missing_bound σ p hd ln J) n
  refine le_trans ?_ tail
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
  let f := fun (I J : Finset C) (w : D → Bool) =>
    if I ⊆ bitMissing S π w then (if J ⊆ bitMissing T σ w then
      voidLaw d p w * weightTail A n I.card J.card else 0) else 0
  calc
    _ = ∑ I ∈ S.powerset, ∑ J ∈ T.powerset, ∑ w : D → Bool, f I J w := by
      refine Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun J hJ => ?_
      rw [← bit_pair_exact π σ p norm (Finset.mem_powerset.mp hI)
        (Finset.mem_powerset.mp hJ) d,mul_comm,Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => by simp only [ite_mul,zero_mul,f]
    _ = ∑ w : D → Bool, ∑ I ∈ S.powerset, ∑ J ∈ T.powerset, f I J w := by
      rw [Finset.sum_comm (s := Finset.univ)]
      exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro w _
      have sub : bitMissing S π w ⊆ S := Finset.filter_subset _ _
      have sub' : bitMissing T σ w ⊆ T := Finset.filter_subset _ _
      simp only [f, ← Finset.ite_sum_zero, restrict_sum sub, restrict_sum sub', ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (subset_pair_bound ha n _ _)
        (voidLaw_nonneg hd hp w)

end Response.Regular


