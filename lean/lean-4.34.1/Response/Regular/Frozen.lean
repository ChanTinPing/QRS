module

public import Response.Regular.ChargedBlock
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A B Γ Δ D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {R : PinRule ι A Γ} {S : PinRule ι B Δ}

def frozen (g : D → Bool → Bool → ℝ) (b : D) (_ _ : Bool) := g b false false

def freezeAt (f : ι → D → Bool → Bool → ℝ) (i l : ι) :=
  if l = i then frozen (f l) else f l

theorem frozen_charge (π : D → A) (σ : D → B) (I : Finset A) (J : Finset B)
    (g : D → Bool → Bool → ℝ) {M : ℝ} (hm : 1 ≤ M) :
    chargedSite π σ I J (frozen g) M ≤ retainedSite π σ I J g := by
  have e (b) : (if π b ∈ I ∨ σ b ∈ J then |stampMass π σ I J (frozen g) b| else 0) = 0 := by
    by_cases h : π b ∈ I <;> by_cases k : σ b ∈ J <;>
      simp [stampMass,mixedDifference,pinDifference,frozen,h,k]
  refine (unmarked_charge π σ I J (frozen g) hm).trans_eq ?_
  simp only [e,Finset.sum_const_zero,zero_div,add_zero]
  rfl

omit [Fintype A] [Fintype B] in
theorem freeze_product (V : PinView R) (W : PinView S)
    (π : D → A) (σ : D → B) (f : ι → D → Bool → Bool → ℝ)
    (x : Γ × Δ) (i : ι) (h : pairedSlots V W x i = (∅,∅)) :
    (∏ l, |siteSum R S π σ f x.1 x.2 l|) =
      ∏ l, |siteSum R S π σ (freezeAt f i) x.1 x.2 l| := by
  apply Finset.prod_congr rfl
  intro l _
  by_cases e : l = i
  · subst l
    rw [site_as_fiber V W,site_as_fiber V W]
    simp only [Prod.mk.eta,h,freezeAt,↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [stamp_blank]
    split
    next k => simp [stampMass,k.1,k.2,mixedDifference,pinDifference,frozen]
    next => rfl
  · simp only [siteSum,pairSite,freezeAt,e,↓reduceIte]

end Response.Regular
