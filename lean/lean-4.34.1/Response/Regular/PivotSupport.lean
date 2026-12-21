module

public import Response.Regular.PivotProjectLaw
@[expose] public section

open Finset Filter Topology Real
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n N : ℕ}
    {f : X → Fin (n+1) → A × A} {p : X → ℝ} {H : A → A → ℝ}
    {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

abbrev Orbit (A : Type) [DecidableEq A] := Set.range (cls (Prod.swap : A × A → A × A))

def rep (b : Orbit A) : A × A := (label_onto Prod.swap b).choose

omit [Fintype A] in
theorem rep_label (b : Orbit A) : label Prod.swap (rep b) = b :=
  (label_onto Prod.swap b).choose_spec

def active (H : A → A → ℝ) : Finset (Orbit A) :=
  univ.filter fun b => histogram (label Prod.swap) b = 2 ∧ 0 < H (rep b).1 (rep b).2

def Lone (H : A → A → ℝ) (o : A) :=
  0 < H o o ∧ ∀ x, x ≠ o → H x x = 0

include g in
theorem no_mass (t : X → ℕ) {a : A × A} (hz : H a.1 a.2 = 0) : joinedCounts f t a = 0 := by
  have e := table_support (tally f t 1 g.hd) g.law g.pos
    (by positivity : 0 < ((n+1:ℕ):ℝ)) hz
  simp [freq] at e
  exact e.resolve_right (by positivity)

include g in
theorem lone_count {o : A} (h : Lone H o) (t : X → ℕ) (a : A × A)
    (e : a.swap = a) (ne : a ≠ (o,o)) : joinedCounts f t a = 0 := by
  have y : a.2 = a.1 := congrArg Prod.fst e
  exact no_mass g t (by rw [y]; exact h.2 _ (fun k => ne (Prod.ext k (y.trans k))))

include g in
theorem absent_class {o : A} (h : Lone H o) (t : X → ℕ) {m : ℕ}
    (size : ∑ a, joinedCounts f t a = m*2)
    (sym : ∀ a, joinedCounts f t a = joinedCounts f t a.swap)
    (b : Orbit A) (ne : b ≠ label Prod.swap (o,o)) (abs : b ∉ active H) :
    collapsed Prod.swap (joinedCounts f t) b = 0 := by
  have e := (orbit_laws Prod.swap_swap _ size sym (o,o) (lone_count g h t)).1 (rep b)
  rw [rep_label] at e
  have v : H (rep b).1 (rep b).2 = 0 := by
    rcases orbit_sizes Prod.swap_swap b with s|s
    · have r : rep b = (rep b).swap := by
        have a := label_size Prod.swap_swap (rep b)
        rw [rep_label,s] at a
        split at a <;> first | assumption | omega
      have u : (rep b).1 = (rep b).2 := congrArg Prod.fst r
      rw [← u]
      apply h.2
      intro q
      apply ne
      exact (rep_label b).symm.trans (congrArg (label Prod.swap) (Prod.ext q (u.symm.trans q)))
    · have y := table_pos g.law (by positivity) (fun x => (g.pos x).le) (rep b).1 (rep b).2
      exact le_antisymm (not_lt.mp fun y => abs (mem_filter.mpr ⟨mem_univ _,s,y⟩)) y
  rw [no_mass g t (a:=rep b) v] at e
  omega

end Response.Regular.Pivot
