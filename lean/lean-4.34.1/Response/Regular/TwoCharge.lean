module

public import Response.Regular.DiscountedTwice
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem drop_two_exp (c b : ι → ℝ) (n : ∀ l, 0 ≤ c l) (h : ∀ l, -1 ≤ b l)
    {i j : ι} (ne : j ≠ i) (m : ∀ l, l ≠ i → l ≠ j → c l ≤ 1+b l) :
    ∏ l, c l ≤ exp (2+∑ l, b l) * c i * c j := by
  have s := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ j⟩
  rw [← Finset.prod_erase_mul _ c (Finset.mem_univ i),← Finset.prod_erase_mul _ c s,
    mul_right_comm _ (c j)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (n i)) (n j)
  refine le_trans (Finset.prod_le_prod₀ (fun l _ => n l)
    (fun l e => (m l (Finset.mem_erase.mp (Finset.mem_erase.mp e).2).1 (Finset.mem_erase.mp e).1).trans
      (by linarith only [add_one_le_exp (b l)] : 1+b l ≤ exp (b l)))) ?_
  rw [← exp_sum,exp_le_exp]
  have a := Finset.sum_erase_add _ b s
  have d := Finset.sum_erase_add _ b (Finset.mem_univ i)
  linarith only [a,d,h i,h j]

variable {A B D : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype D]

theorem charge_nonneg (proj : D → A) (σ : D → B) (I : Finset A) (J : Finset B)
    (f : D → Bool → Bool → ℝ) {M : ℝ} (hm : 1 ≤ M) :
    0 ≤ chargedSite proj σ I J f M := by
  have n : 0 ≤ M := by linarith
  exact Finset.sum_nonneg fun t _ => div_nonneg (abs_nonneg _) (pow_nonneg n _)

theorem two_charge_bound (proj : D → A) (σ : D → B) (I : Finset A) (J : Finset B)
    (f g : ι → D → Bool → Bool → ℝ) {M : ℝ} (hm : 1 ≤ M) (z : ℝ)
    (b : ι → ℝ) (h : ∀ l, -1 ≤ b l)
    (u : ∀ l, chargedSite proj σ I J (fun a s t => f l a s t + z*g l a s t) M ≤ 1+b l)
    {i j : ι} (ne : j ≠ i) :
    (∏ l, chargedSite proj σ I J (twoSlotTest f g z i j l) M) ≤
      exp (2+∑ l, b l) * chargedSite proj σ I J (g i) M * chargedSite proj σ I J (g j) M := by
  have a (l) (p : l = i ∨ l = j) : twoSlotTest f g z i j l = g l := by
    funext x
    exact ite_eq_left p
  have m (l) (n : l ≠ i) (q : l ≠ j) :
      chargedSite proj σ I J (twoSlotTest f g z i j l) M ≤ 1+b l := by
    have e : twoSlotTest f g z i j l = fun x s t => f l x s t + z*g l x s t := by
      funext x
      exact ite_eq_right (not_or.mpr ⟨n,q⟩)
    rw [e]
    exact u l
  have c := drop_two_exp _ b (fun l => charge_nonneg proj σ I J (twoSlotTest f g z i j l) hm) h ne m
  rw [a i (Or.inl rfl),a j (Or.inr rfl)] at c
  exact c

end Response.Regular
