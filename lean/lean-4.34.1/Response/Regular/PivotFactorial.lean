module

public import Response.Regular.PivotRatio
public import Response.Regular.PivotClasses
public import Response.Regular.PivotRealize
@[expose] public section

open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] {τ : A → A}

def classCounts (τ : A → A) (w : I × Bool → A) (c : Set.range (cls τ)) :=
  histogram (label τ ∘ w) c / 2

omit [DecidableEq I] [Fintype A] in
theorem counts_formula (inv : Function.Involutive τ) (w : I × Bool → A)
    (v : I → A) (h : histogram w = histogram (dup τ v)) :
    classCounts τ w = histogram (label τ ∘ v) := by
  obtain ⟨σ,e⟩ := same_counts h.symm
  have t : label τ ∘ w = (label τ ∘ dup τ v) ∘ σ := by rw [← e]; rfl
  funext c
  rw [classCounts,t,histogram_comp]
  have z (i : I) : label τ (τ (v i)) = label τ (v i) := (label_iff inv _ _).mpr (.inr rfl)
  simp only [hist_sum,Fintype.sum_prod_type,Fintype.sum_bool,Function.comp_apply,
    dup,Bool.false_eq_true,↓reduceIte,z,sum_add_distrib]
  omega

theorem factorial_ratio (inv : Function.Involutive τ) (w : I × Bool → A)
    (sym : ∀ a, histogram w a = histogram w (τ a))
    (z : A) (only : ∀ a, τ a = a → a ≠ z → histogram w a = 0) :
    matching τ w =
      ((Fintype.card I).factorial:ℝ) * (∏ a, ((histogram w a).factorial:ℝ)) *
        (∏ b, (histogram (label τ) b:ℝ) ^ classCounts τ w b) /
      (((Fintype.card (I × Bool)).factorial:ℝ) * ∏ b, ((classCounts τ w b).factorial:ℝ)) := by
  obtain ⟨v,h⟩ := realize_pairs inv w sym (even_fixed inv w sym z only)
  rw [counts_formula inv w v h]
  exact exact_matching inv (label_onto τ) (label_iff inv) w v h

end Response.Regular.Pivot
