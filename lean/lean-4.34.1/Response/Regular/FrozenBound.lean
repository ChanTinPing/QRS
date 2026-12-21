module

public import Response.Regular.Frozen
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {ι A B Γ Δ D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {R : PinRule ι A Γ} {S : PinRule ι B Δ}

theorem frozen_bound (V : PinView R) (W : PinView S) (I : Finset A) (J : Finset B)
    (proj : D → A) (σ : D → B) (f : ι → D → Bool → Bool → ℝ)
    {M : ℝ} (hm : 1 ≤ M) (b : ι → ℝ) (h : ∀ l, -1 ≤ b l)
    {i j : ι} (ne : j ≠ i)
    (u : ∀ l, l ≠ i → l ≠ j → chargedSite proj σ I J (f l) M ≤ 1+b l) :
    (∑ x ∈ selectionBlock V W I J, ∏ l, |siteSum R S proj σ (freezeAt f i) x.1 x.2 l|) ≤
      M^(I.card+J.card) * (exp (2+∑ l, b l) * retainedSite proj σ I J (f i) *
        chargedSite proj σ I J (f j) M) := by
  refine (discounted_site_sum V W I J proj σ (freezeAt f i) hm).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
  have m (l) (n : l ≠ i) (q : l ≠ j) :
      chargedSite proj σ I J (freezeAt f i l) M ≤ 1+b l := by
    simpa [freezeAt,n] using u l n q
  refine (drop_two_exp _ b (fun l => charge_nonneg proj σ I J (freezeAt f i l) hm) h ne m).trans ?_
  simp only [freezeAt,ne,↓reduceIte]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (frozen_charge proj σ I J _ hm) (exp_pos _).le) (charge_nonneg proj σ I J _ hm)

end Response.Regular
