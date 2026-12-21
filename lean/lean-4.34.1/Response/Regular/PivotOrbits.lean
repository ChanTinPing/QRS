module

public import Response.Regular.PivotProject
public import Response.Regular.PivotWays
@[expose] public section

open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot
variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {τ : A → A} {p : A → B}

omit [DecidableEq I] [Fintype A] [Fintype B] in
theorem orbit_hist (inv : Function.Involutive τ)
    (orb : ∀ a b, p b = p a ↔ b = a ∨ b = τ a)
    (v : I → A) (a : A) :
    histogram (dup τ v) a =
      (if a = τ a then 2 else 1) * histogram (p ∘ v) (p a) := by
  rw [dup_hist τ inv]
  simp only [hist_sum,Function.comp_apply,orb,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : a = τ a
  · simp only [← e,↓reduceIte,or_self,two_mul]
  · have h : v i = a → v i ≠ τ a := fun g u => e (g.symm.trans u)
    split_ifs <;> first | omega | tauto

omit [DecidableEq I] [Fintype A] [Fintype B] in
theorem equal_dup (inv : Function.Involutive τ) (surj : Function.Surjective p)
    (orb : ∀ a b, p b = p a ↔ b = a ∨ b = τ a) (u v : I → A) :
    histogram (dup τ u) = histogram (dup τ v) ↔ histogram (p ∘ u) = histogram (p ∘ v) := by
  constructor
  · intro h
    funext b
    obtain ⟨a,rfl⟩ := surj b
    have e := congrFun h a
    rw [orbit_hist inv orb,orbit_hist inv orb] at e
    split at e <;> omega
  · intro h
    funext a
    rw [orbit_hist inv orb,orbit_hist inv orb,h]

theorem quotient_hits (inv : Function.Involutive τ) (surj : Function.Surjective p)
    (orb : ∀ a b, p b = p a ↔ b = a ∨ b = τ a) (v : I → A) :
    hits I τ (histogram (dup τ v)) =
      ways I (histogram (p ∘ v)) * ∏ b, (histogram p b:ℝ) ^ histogram (p ∘ v) b := by
  simp only [hits,equal_dup inv surj orb]
  exact projected_ways _ _

end Response.Regular.Pivot
