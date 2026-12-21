module

public import Response.Regular.PinRule
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A B Γ Δ D : Type*} [Fintype ι]

def mixedDifference (f : Bool → Bool → ℝ) (s t : Bool) :=
  pinDifference (fun j => pinDifference (fun i => f i j) s) t

def pairSite (R : PinRule ι A Γ) (S : PinRule ι B Δ) (π : D → A) (σ : D → B)
    (f : ι → D → Bool → Bool → ℝ) (g : Γ) (h : Δ) (i : ι) (b : D) :=
  R.permit g i (π b) * S.permit h i (σ b) *
    mixedDifference (f i b) (R.flag g i (π b)) (S.flag h i (σ b))

theorem pair_word_expansion (R : PinRule ι A Γ) (S : PinRule ι B Δ) (π : D → A) (σ : D → B)
    (f : ι → D → Bool → Bool → ℝ) (x : ι → D) :
    R.event (π ∘ x) * S.event (σ ∘ x) *
      (∏ i, f i (x i) (R.mark (π ∘ x) i) (S.mark (σ ∘ x) i)) =
    ∑ g ∈ R.states, ∑ h ∈ S.states, R.coeff g * S.coeff h * ∏ i, pairSite R S π σ f g h i (x i) := by
  let a := π ∘ x
  let b := σ ∘ x
  let F := fun i u => f i (x i) u (S.mark b i)
  change R.event a * S.event b * (∏ i, F i (R.mark a i)) = _
  rw [mul_right_comm,R.expand,Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  let G := fun i v => pinDifference (fun u => f i (x i) u v) (R.flag g i (a i))
  change R.coeff g * (∏ i, R.permit g i (a i) * G i (S.mark b i)) * S.event b = _
  rw [Finset.prod_mul_distrib,← mul_assoc,mul_assoc,mul_comm _ (S.event b),S.expand,Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold pairSite mixedDifference
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  simp only [G,a,b,Function.comp_apply]
  ring

theorem paired_pin_expansion [DecidableEq ι] [Fintype D] (R : PinRule ι A Γ) (S : PinRule ι B Δ)
    (π : D → A) (σ : D → B) (f : ι → D → Bool → Bool → ℝ) :
    (∑ x : ι → D, R.event (π ∘ x) * S.event (σ ∘ x) *
      (∏ i, f i (x i) (R.mark (π ∘ x) i) (S.mark (σ ∘ x) i))) =
    ∑ g ∈ R.states, ∑ h ∈ S.states, R.coeff g * S.coeff h *
      ∏ i, ∑ b, pairSite R S π σ f g h i b := by
  simp_rw [pair_word_expansion]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.mul_sum,Fintype.prod_sum]

end Response.Regular
