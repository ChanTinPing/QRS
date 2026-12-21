module

public import Response.Regular.UnmarkedCharge
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A B Γ Δ D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]

def twoSlotTest (f g : ι → D → Bool → Bool → ℝ) (z : ℝ) (i j l : ι) (b : D) :=
  if l = i ∨ l = j then g l b else (fun s t => f l b s t + z*g l b s t)

theorem twice_as_product (R : PinRule ι A Γ) (S : PinRule ι B Δ)
    (π : D → A) (σ : D → B) (f g : ι → D → Bool → Bool → ℝ)
    (u : Γ) (v : Δ) (z : ℝ) :
    twiceMarked Finset.univ (siteSum R S π σ f u v) (siteSum R S π σ g u v) z =
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        ∏ l, siteSum R S π σ (twoSlotTest f g z i j) u v l := by
  unfold twiceMarked onceMarked
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j h => ?_
  have a (l) (hl : l = i ∨ l = j) :
      siteSum R S π σ (twoSlotTest f g z i j) u v l = siteSum R S π σ g u v l := by
    simp only [siteSum,pairSite,twoSlotTest,hl,↓reduceIte]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ h,a i (Or.inl rfl),a j (Or.inr rfl)]
  congr 2
  refine Finset.prod_congr rfl fun l m => ?_
  obtain ⟨q,r⟩ := Finset.mem_erase.mp m
  have n := (Finset.mem_erase.mp r).1
  unfold siteSum
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [pairSite,twoSlotTest,n,q,or_self,↓reduceIte,mixed_difference_linear (f l b) (g l b)]
  ring

end Response.Regular
