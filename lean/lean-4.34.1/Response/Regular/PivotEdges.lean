module

public import Response.Regular.PivotGaussian
public import Response.Regular.PivotIntegral
@[expose] public section

open Finset Filter Topology Real
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot

variable {A : Type} [Fintype A] [DecidableEq A] (H : A → A → ℝ)

def edge (i : ↥(active H)) := rep i.val

theorem edge_inj : Function.Injective (edge H) := by
  intro i j h
  have t := congrArg (label Prod.swap) h
  simp only [edge,rep_label] at t
  exact Subtype.ext t

theorem edge_ne (i j : ↥(active H)) : edge H i ≠ (edge H j).swap := by
  intro h
  have e : label Prod.swap (edge H i) = label Prod.swap (edge H j) :=
    (label_iff Prod.swap_swap _ _).mpr (.inr h)
  simp only [edge,rep_label] at e
  have eq : i = j := Subtype.ext e
  subst j
  have u := label_size Prod.swap_swap (edge H i)
  rw [ite_eq_left h] at u
  unfold edge at u
  rw [rep_label,(mem_filter.mp i.property).2.1] at u
  omega

theorem edge_wt (i : ↥(active H)) : 0 < H (edge H i).1 (edge H i).2 :=
  (mem_filter.mp i.property).2.2

variable {H} {X : Type} [Fintype X] {n : ℕ}
    {f : X → Fin (n+1) → A × A} {p : X → ℝ}
    {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

theorem edge_cover (sym : ∀ a b, H a b = H b a) (a : A × A)
    (pos : 0 < H a.1 a.2) (ne : a ≠ a.swap) :
    ∃ i : ↥(active H), edge H i = a ∨ edge H i = a.swap := by
  let b := label Prod.swap a
  have e : rep b = a ∨ rep b = a.swap := (label_iff Prod.swap_swap _ _).mp (rep_label b)
  refine ⟨⟨b,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩,e⟩
  · rw [label_size Prod.swap_swap,ite_eq_right ne]
  · rcases e with h|h
    · rw [h]; exact pos
    · rw [h,sym]; exact pos

include g in
theorem reversal (sym : ∀ a b, H a b = H b a) (t : X → ℕ)
    (e : ∀ i, joinedCounts f t (edge H i) = joinedCounts f t (edge H i).swap)
    (a : A × A) : joinedCounts f t a = joinedCounts f t a.swap := by
  by_cases ne : a = a.swap
  · exact congrArg _ ne
  rcases (table_pos g.law (by positivity) (fun x => (g.pos x).le) a.1 a.2).eq_or_lt with h|h
  · rw [no_mass g t (a:=a) h.symm,no_mass g t (a:=a.swap) (by rw [sym]; exact h.symm)]
  obtain ⟨i,u|u⟩ := edge_cover sym _ h ne
  · simpa only [u] using e i
  · simpa only [u,Prod.swap_swap] using (e i).symm

end Response.Regular.Pivot
