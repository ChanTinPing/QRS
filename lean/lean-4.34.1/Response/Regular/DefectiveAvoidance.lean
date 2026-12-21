module

public import Response.Regular.BadSubsetPair
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {A D : Type*} [DecidableEq A] [Fintype D] [DecidableEq D]

theorem defective_avoidance (proj σ : D → A) (p : D → ℝ) (np : ∀ i, 0 ≤ p i)
    (norm : ∑ i, p i = 1) {S T U : Finset A} (su : S ⊆ U) (tu : T ⊆ U)
    (B C : Finset A) {b : ℝ}
    (lm : ∀ i ∈ S \ B, b ≤ ∑ a, if proj a = i then p a else 0)
    (ln : ∀ i ∈ T \ C, b ≤ ∑ a, if σ a = i then p a else 0)
    {M d : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ d) :
    (∑ I ∈ S.powerset, ∑ J ∈ T.powerset,
      M^(I.card+J.card)*exp (-d*(1-avoidPair proj σ p I J))) ≤
      (1+M)^(B.card+C.card) * (2*exp (U.card*((1+M)^2*exp (-d*b)))) := by
  let f := fun I J => exp (-d*(1-avoidPair proj σ p I J))
  refine (bad_subset_pair S T B C f hm (fun _ _ => (exp_pos _).le)
    (fun _ _ _ _ i j => avoidance_antitone proj σ p np hd i j)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := exp_pin_tail proj σ p np norm (Finset.sdiff_subset.trans su)
    (Finset.sdiff_subset.trans tu) lm ln hm (le_refl 1) hd 0
  simpa [weightTail,f] using h

end Response.Regular
