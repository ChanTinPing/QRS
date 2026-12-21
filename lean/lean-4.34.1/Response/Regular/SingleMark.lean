module

public import Response.Regular.FrozenBound
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {ι A B Γ Δ D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {R : PinRule ι A Γ} {S : PinRule ι B Δ}

/-- When at most one mark can carry a pin, retain a signed derivative
at one of the two marks. This removes the square of the switched row. -/
theorem single_mark (V : PinView R) (W : PinView S) (I : Finset A) (J : Finset B)
    (proj : D → A) (σ : D → B) (f g : D → Bool → Bool → ℝ)
    {M : ℝ} (hm : 1 ≤ M) (z b : ℝ) (h : -1 ≤ b)
    (u : chargedSite proj σ I J (fun a s t => f a s t + z*g a s t) M ≤ 1+b)
    {i j : ι} (ne : j ≠ i)
    (one : ∀ x ∈ selectionBlock V W I J,
      pairedSlots V W x i = (∅,∅) ∨ pairedSlots V W x j = (∅,∅)) :
    let F := twoSlotTest (fun _ => f) (fun _ => g) z i j
    (∑ x ∈ selectionBlock V W I J, ∏ l, |siteSum R S proj σ F x.1 x.2 l|) ≤
      2 * (M^(I.card+J.card) * (exp (2+Fintype.card ι * b) * retainedSite proj σ I J g *
        chargedSite proj σ I J g M)) := by
  intro F
  let U := selectionBlock V W I J
  let P := fun k (x : Γ × Δ) => ∏ l, |siteSum R S proj σ (freezeAt F k) x.1 x.2 l|
  have n (k x) : 0 ≤ P k x := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have e (l : ι) (m : l = i ∨ l = j) : F l = g := by
    funext a; exact ite_eq_left m
  have m (l : ι) (a : l ≠ i) (c : l ≠ j) : chargedSite proj σ I J (F l) M ≤ 1+b := by
    have eq : F l = fun a s t => f a s t + z*g a s t := by
      funext x; exact ite_eq_right (not_or.mpr ⟨a,c⟩)
    rw [eq]; exact u
  refine le_trans (b := ∑ x ∈ U, (P i x + P j x)) (Finset.sum_le_sum fun x hx => ?_) ?_
  · rcases one x hx with hi | hj
    · exact le_add_of_le_of_nonneg (freeze_product V W proj σ F x i hi).le (n j x)
    · exact le_add_of_nonneg_of_le (n i x) (freeze_product V W proj σ F x j hj).le
  rw [Finset.sum_add_distrib,two_mul]
  have a := frozen_bound V W I J proj σ F hm (fun _ => b) (fun _ => h) ne m
  have c := frozen_bound V W I J proj σ F hm (fun _ => b) (fun _ => h) ne.symm (fun l q r => m l r q)
  simp only [e i (Or.inl rfl),e j (Or.inr rfl),Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at a c
  exact add_le_add a c

end Response.Regular
