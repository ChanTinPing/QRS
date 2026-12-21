module

public import Response.Regular.PairedPinExpansion
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A B Γ Δ D : Type*} [Fintype ι]

theorem mixed_difference_linear (f g : Bool → Bool → ℝ) (z : ℝ) (s t : Bool) :
    mixedDifference (fun i j => f i j + z*g i j) s t =
      mixedDifference f s t + z*mixedDifference g s t := by
  cases s <;> cases t <;> simp [mixedDifference,pinDifference] <;> ring

def pinMoment [DecidableEq ι] [Fintype D] (R : PinRule ι A Γ) (S : PinRule ι B Δ)
    (π : D → A) (σ : D → B) (f : ι → D → Bool → Bool → ℝ) :=
  ∑ x : ι → D, R.event (π ∘ x) * S.event (σ ∘ x) *
    (∏ i, f i (x i) (R.mark (π ∘ x) i) (S.mark (σ ∘ x) i))

def siteSum [Fintype D] (R : PinRule ι A Γ) (S : PinRule ι B Δ)
    (π : D → A) (σ : D → B) (f : ι → D → Bool → Bool → ℝ)
    (g : Γ) (h : Δ) (i : ι) := ∑ b, pairSite R S π σ f g h i b

theorem affine_pin_moment [DecidableEq ι] [Fintype D] (R : PinRule ι A Γ) (S : PinRule ι B Δ)
    (π : D → A) (σ : D → B) (f g : ι → D → Bool → Bool → ℝ) (z : ℝ) :
    pinMoment R S π σ (fun i b s t => f i b s t + z*g i b s t) =
      ∑ u ∈ R.states, ∑ v ∈ S.states, R.coeff u * S.coeff v *
        ∏ i, (siteSum R S π σ f u v i + z*siteSum R S π σ g u v i) := by
  rw [pinMoment,paired_pin_expansion R S π σ (fun i b s t => f i b s t + z*g i b s t)]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold siteSum
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold pairSite
  rw [mixed_difference_linear (f i b) (g i b)]
  ring

theorem pin_at_zero [Fintype D] (R : PinRule ι A Γ) (S : PinRule ι B Δ)
    (π : D → A) (σ : D → B) (f : ι → D → ℝ) (g : Γ) (h : Δ) (i : ι) :
    siteSum R S π σ (fun j b _ _ => f j b) g h i =
      ∑ b, if R.flag g i (π b) || S.flag h i (σ b) then 0
        else R.permit g i (π b) * S.permit h i (σ b) * f i b := by
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold pairSite
  cases R.flag g i (π b) <;> cases S.flag h i (σ b) <;> simp [mixedDifference,pinDifference]

end Response.Regular
