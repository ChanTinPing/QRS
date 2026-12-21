module

public import Response.Regular.AffinePins
public import Response.Regular.SecondRemainder
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A B Γ Δ D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]

theorem pin_remainder (R : PinRule ι A Γ) (S : PinRule ι B Δ)
    (π : D → A) (σ : D → B) (f g : ι → D → Bool → Bool → ℝ) (q : ℝ)
    (F : ℝ → ℝ) (eq : ∀ z, F z =
      q * pinMoment R S π σ (fun i b s t => f i b s t + z*g i b s t)) :
    ∃ z ∈ Set.Ioo (0:ℝ) 1, 2*(F 1 - F 0 - deriv F 0) =
      q * ∑ u ∈ R.states, ∑ v ∈ S.states, R.coeff u * S.coeff v *
        twiceMarked Finset.univ (siteSum R S π σ f u v) (siteSum R S π σ g u v) z := by
  let a := siteSum R S π σ f
  let b := siteSum R S π σ g
  let G := fun z => q * ∑ u ∈ R.states, ∑ v ∈ S.states, R.coeff u * S.coeff v *
    onceMarked Finset.univ (a u v) (b u v) z
  let H := fun z => q * ∑ u ∈ R.states, ∑ v ∈ S.states, R.coeff u * S.coeff v *
    twiceMarked Finset.univ (a u v) (b u v) z
  apply second_remainder (G:=G) (H:=H)
  · intro z
    have e : F = fun x => q * ∑ u ∈ R.states, ∑ v ∈ S.states, R.coeff u * S.coeff v *
        ∏ i, (a u v i + x*b u v i) := by
      ext x
      rw [eq,affine_pin_moment]
    rw [e]
    exact (HasDerivAt.fun_sum (u:=R.states) fun u _ =>
      HasDerivAt.fun_sum (u:=S.states) fun v _ =>
        (mark_product Finset.univ (a u v) (b u v) z).const_mul (R.coeff u * S.coeff v)).const_mul q
  · intro z
    exact (HasDerivAt.fun_sum (u:=R.states) fun u _ =>
      HasDerivAt.fun_sum (u:=S.states) fun v _ =>
        (mark_twice Finset.univ (a u v) (b u v) z).const_mul (R.coeff u * S.coeff v)).const_mul q

end Response.Regular
