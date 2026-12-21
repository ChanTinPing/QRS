module

public import Response.Regular.ResidualUse
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {p : ℝ}

def blanks (y : StarWord C (n+1)) : ℝ :=
  ∑ j, if y j = none then (1:ℝ) else 0

def factor (p : ℝ) (i : Fin (n+1)) (c a : C) (j : Fin (n+1)) (b : Option C) :=
  if j = i then (if b = none then plantedLetter C p none else 0)
    else (if b = some c ∨ b = some a then 0 else plantedLetter C p b)

theorem factor_sum (i : Fin (n+1)) (p : ℝ) {c a : C} (h : c ≠ a) (j : Fin (n+1)) :
    (∑ b, factor p i c a j b) = if j = i then 1-Fintype.card C*p else 1-2*p := by
  by_cases ne : j = i
  · simp [factor,ne,plantedLetter]
  have t (u) : factor p i c a j u = plantedLetter C p u - (if u = some c then p else 0)
      - (if u = some a then p else 0) := by
    by_cases q : u = some c
    · simp [factor,q,ne,plantedLetter,h]
    by_cases s : u = some a
    · simp [factor,s,ne,plantedLetter,h.symm]
    simp [factor,q,s,ne]
  simp only [t,sum_sub_distrib,letter_unit]
  simp [ne]
  ring

theorem single_blank (p : ℝ) (i j : Fin (n+1)) {c a : C} (h : c ≠ a) :
    (∑ y, charge p i c a y * (if y j = none then (1:ℝ) else 0)) *
      (if j = i then 1-Fintype.card C*p else 1-2*p) =
      (∑ y, charge p i c a y) * (1-Fintype.card C*p) := by
  let f := factor p i c a
  let g (l) (u : Option C) := f l u * (if l = j then if u = none then (1:ℝ) else 0 else 1)
  have e (y : StarWord C (n+1)) :
      charge p i c a y * (if y j = none then (1:ℝ) else 0) = ∏ l, g l (y l) := by
    simp only [g,prod_mul_distrib,prod_ite_eq',mem_univ,↓reduceIte]
    rfl
  have t : (∑ u, g j u) = (1-Fintype.card C*p) := by
    simp [g,f,factor,plantedLetter,mul_ite]
  simp only [e]
  change _ = (∑ y : StarWord C (n+1), ∏ l, f l (y l)) * _
  rw [← Fintype.prod_sum g,← Fintype.prod_sum f,Fin.prod_univ_succAbove _ j,
    Fin.prod_univ_succAbove (fun l => ∑ u, f l u) j,t,factor_sum _ _ h j]
  have s (l : Fin n) (u) : g (j.succAbove l) u = f (j.succAbove l) u := by
    simp [g]
  simp only [s]
  ring

end Response.Regular.Residual
