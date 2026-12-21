module

public import Response.Regular.TwiceProduct
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A B Γ Δ D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {R : PinRule ι A Γ} {S : PinRule ι B Δ}

theorem discounted_twice (V : PinView R) (W : PinView S) (I : Finset A) (J : Finset B)
    (π : D → A) (σ : D → B) (f g : ι → D → Bool → Bool → ℝ)
    {M : ℝ} (hm : 1 ≤ M) (z : ℝ) :
    (∑ x ∈ selectionBlock V W I J,
      |twiceMarked Finset.univ (siteSum R S π σ f x.1 x.2) (siteSum R S π σ g x.1 x.2) z|) ≤
      M^(I.card+J.card) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        ∏ l, chargedSite π σ I J (twoSlotTest f g z i j l) M := by
  let P := fun (x : Γ × Δ) (i j : ι) =>
    ∏ l, |siteSum R S π σ (twoSlotTest f g z i j) x.1 x.2 l|
  have e (x : Γ × Δ) :
      |twiceMarked Finset.univ (siteSum R S π σ f x.1 x.2) (siteSum R S π σ g x.1 x.2) z| ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, P x i j := by
    rw [twice_as_product]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    simp only [P,Finset.abs_prod]
  refine (Finset.sum_le_sum fun x _ => e x).trans ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => discounted_site_sum V W I J π σ (twoSlotTest f g z i j) hm

end Response.Regular
