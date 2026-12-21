module

public import Response.Regular.PivotOrbits
@[expose] public section

open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot
variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {τ : A → A} {p : A → B}

theorem exact_matching (inv : Function.Involutive τ) (surj : Function.Surjective p)
    (orb : ∀ a b, p b = p a ↔ b = a ∨ b = τ a)
    (w : I × Bool → A) (v : I → A) (eq : histogram w = histogram (dup τ v)) :
    matching τ w =
      ((Fintype.card I).factorial:ℝ) * (∏ a, ((histogram w a).factorial:ℝ)) *
        (∏ b, (histogram p b:ℝ) ^ histogram (p ∘ v) b) /
      (((Fintype.card (I × Bool)).factorial:ℝ) * ∏ b, ((histogram (p ∘ v) b).factorial:ℝ)) := by
  have t := orbit τ w
  rw [eq,quotient_hits inv surj orb,← eq] at t
  rw [eq_div_iff (mul_pos (by positivity)
    (prod_pos (fun _ _ => by positivity))).ne',← ways_exact w,← ways_exact (p ∘ v)]
  rw [← mul_assoc,← mul_assoc,t]
  ring

omit [Fintype A] in
theorem matching_witness (τ : A → A) (w : I × Bool → A) (h : matching τ w ≠ 0) :
    ∃ v : I → A, histogram w = histogram (dup τ v) := by
  by_contra! e
  apply h
  have z (σ : Perm (I × Bool)) :
      w ∘ σ ≠ dup τ (fun i => (w ∘ σ) (i,false)) := by
    intro g
    apply e (fun i => (w ∘ σ) (i,false))
    exact (histogram_comp w σ).symm.trans (congrArg histogram g)
  simp only [matching,fit,z,↓reduceIte,sum_const_zero,zero_div]

end Response.Regular.Pivot
