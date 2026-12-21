module

public import Response.Regular.ResidualMean
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {p : ℝ}

def charge (p : ℝ) (i : Fin (n+1)) (c a : C) (y : StarWord C (n+1)) :=
  ∏ j, if j = i then (if y j = none then plantedLetter C p none else 0)
    else (if y j = some c ∨ y j = some a then 0 else plantedLetter C p (y j))

theorem charge_sum (p : ℝ) (i : Fin (n+1)) {c a : C} (h : c ≠ a) :
    (∑ y, charge p i c a y) = (1-Fintype.card C*p)*(1-2*p)^n := by
  let f (j : Fin (n+1)) (u : Option C) :=
    if j = i then (if u = none then plantedLetter C p none else 0)
    else (if u = some c ∨ u = some a then 0 else plantedLetter C p u)
  have e (j) (ne : j ≠ i) : (∑ u, f j u) = 1-2*p := by
    have t (u) : f j u = plantedLetter C p u - (if u = some c then p else 0)
        - (if u = some a then p else 0) := by
      by_cases q : u = some c
      · simp [f,q,ne,plantedLetter,h]
      by_cases s : u = some a
      · simp [f,s,ne,plantedLetter,h.symm]
      simp [f,q,s,ne]
    simp only [t,sum_sub_distrib,letter_unit]
    simp
    ring
  change (∑ y : StarWord C (n+1), ∏ j, f j (y j)) = _
  rw [← Fintype.prod_sum f,Fin.prod_univ_succAbove _ i]
  simp only [e _ (Fin.succAbove_ne _ _),prod_const,card_univ,Fintype.card_fin]
  simp [f,plantedLetter]

theorem charge_nn (hl : ∀ a, 0 < plantedLetter C p a)
    (i : Fin (n+1)) (c a : C) (y : StarWord C (n+1)) :
    0 ≤ charge p i c a y := by
  refine prod_nonneg fun j _ => ?_
  split_ifs <;> first | exact (hl _).le | exact le_rfl

end Response.Regular.Residual
