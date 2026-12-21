module

public import Response.Regular.PivotStock
public import Response.Regular.PivotOrbits
public import Response.Regular.LowTypes
@[expose] public section

open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot

variable {C V E : Type} [Fintype C] [DecidableEq C] [Fintype E] {n : ℕ}

theorem port_diag (x : GoodWord C (n+1)) (i : Fin (n+1))
    (h : signal (without x.val i) = x.val i) : x.val i = none := by
  cases e : x.val i with
  | none => rfl
  | some a =>
    have u : absent (hardSet C) (without x.val i) = {some a} :=
      (signal_spec _ (valid_without _ _ x.property) _).mp (h.trans e)
    have v := x.property
    rw [unmarked x.val i,u,e] at v
    simp at v

theorem single_diag (φ : E × Bool ≃ V × Fin (n+1)) (x : V → GoodWord C (n+1))
    (a : Option C × Option C) (ha : a.swap = a) (ne : a ≠ (none,none)) :
    histogram (Low.labels φ (fun w : GoodWord C (n+1) => portPair w.val) x) a = 0 := by
  rw [hist_sum]
  refine sum_eq_zero fun i _ => ite_eq_right ?_
  intro e
  apply ne
  subst a
  have t := port_diag (x (φ i).1) (φ i).2 (congrArg Prod.snd ha)
  exact Prod.ext ((congrArg Prod.snd ha).trans t) t

theorem double_diag (φ : E × Bool ≃ V × Fin (n+1)) (x : V → TwoWords C n)
    (a : Labels C × Labels C) (ha : a.swap = a) (ne : a ≠ ((none,none),(none,none))) :
    histogram (Low.labels φ wordPorts x) a = 0 := by
  rw [hist_sum]
  refine sum_eq_zero fun i _ => ite_eq_right ?_
  intro e
  apply ne
  subst a
  have t := port_diag (x (φ i).1).1 (φ i).2 (congrArg Prod.fst (congrArg Prod.snd ha))
  have s := port_diag (x (φ i).1).2 (φ i).2 (congrArg Prod.snd (congrArg Prod.snd ha))
  exact Prod.ext ((congrArg Prod.snd ha).trans (Prod.ext t s)) (Prod.ext t s)

end Response.Regular.Pivot
