module

public import Response.Regular.OrdinaryMiddle
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular

theorem incidence_transfer {X Y : Type*} (s : Finset X) (t : Finset Y)
    (f : X → ℝ) (g : Y → ℝ) (W : X → Y → ℝ) {a b : ℝ}
    (forward : ∀ i ∈ s, exp a * f i ≤ ∑ j ∈ t, W i j)
    (reverse : ∀ j ∈ t, (∑ i ∈ s, W i j) ≤ exp b * g j) :
    (∑ i ∈ s, f i) ≤ exp (b-a) * ∑ j ∈ t, g j := by
  have u := Finset.sum_le_sum forward
  have v := Finset.sum_le_sum reverse
  rw [Finset.sum_comm,← Finset.mul_sum] at u
  rw [← Finset.mul_sum] at v
  rw [exp_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact u.trans v

theorem shuffled_transfer {V I X Y : Type} [Fintype I] [DecidableEq I]
    (v : I → V) (s : Finset X) (t : Finset Y)
    (f : (I → V) → X → ℝ) (g : (I → V) → Y → ℝ)
    (W : (I → V) → X → Y → ℝ) {a b : ℝ}
    (forward : ∀ σ : Equiv.Perm I, ∀ i ∈ s,
      exp a * f (v ∘ σ) i ≤ ∑ j ∈ t, W (v ∘ σ) i j)
    (reverse : ∀ σ : Equiv.Perm I, ∀ j ∈ t,
      (∑ i ∈ s, W (v ∘ σ) i j) ≤ exp b * g (v ∘ σ) j) :
    Profile.shuffled v (fun w => ∑ i ∈ s, f w i) ≤
      exp (b-a) * Profile.shuffled v (fun w => ∑ j ∈ t, g w j) := by
  unfold Profile.shuffled
  rw [← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
  exact incidence_transfer s t _ _ _ (forward σ) (reverse σ)

end Response.Regular
