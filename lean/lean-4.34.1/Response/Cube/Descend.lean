module

public import Response.Cube.Cursor
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock
variable {d n m : ℕ} {K W : Finset (Edge d)} {ρ : Ranking K}
    {x : K → ℝ} {t : ℝ} {q : EventSlot d}
    {B : W → RowData d (n+1) m} {F : Finset (EventSlot d)}
    {ω : Outcome d}

/-- Child rows of a particular candidate, with their physical
directions and the active-clock labels used for the recursive merge. -/
structure Descent (B : W → RowData d (n+1) m) (x : K → ℝ) (q : EventSlot d)
    (L : kids q → RowData d n (d-2)) where
  owner : q.1 ∈ W
  idx : Fin m
  label : kids q ≃ Fin 3
  slot : (B ⟨q.1,owner⟩).dir idx = q.2
  inj : Function.Injective (B ⟨q.1,owner⟩).dir
  clock : ∀ e : kids q, value x e.val = ((B ⟨q.1,owner⟩).slots idx (label e)).1
  rows : ∀ e : kids q, (L e).slots = ((B ⟨q.1,owner⟩).slots idx (label e)).2

namespace Descent
variable {L : kids q → RowData d n (d-2)} (g : Descent B x q L)

include g

theorem iff_clear (ord : x ∈ bin t ρ) (mem : q ∈ agenda ρ W) :
    succeeds B t q ↔ mergeClear L x t := by
  let y := (B ⟨q.1,g.owner⟩).slots g.idx
  have s : succeeds B t q ↔ allThree d (n+1) y t := by
    constructor
    · rintro ⟨h,i,eq,all⟩
      have e : i = g.idx := g.inj (eq.trans g.slot.symm)
      subst i
      exact all
    · exact fun a => ⟨g.owner,g.idx,g.slot,a⟩
  have le : ∀ e : kids q, value x e.val ≤ t := by
    intro e
    rw [agrees _ ((event_mem.mp mem).2.2.1 e.property)]
    exact active_iff.mp ord.1 _
  rw [s]
  constructor
  · intro h e
    have a := (h (g.label e)).2
    unfold RowData.clearTo
    rw [min_eq_left (le e),g.clock,g.rows]
    exact (Route.clear_pass _ _ _).mpr a
  · intro h i
    obtain ⟨e,rfl⟩ := g.label.surjective i
    have a := h e
    unfold RowData.clearTo at a
    rw [min_eq_left (le e),g.clock,g.rows] at a
    exact ⟨(g.clock e).symm.le.trans (le e),(Route.clear_pass _ _ _).mp a⟩

theorem other_rows (ord : x ∈ bin t ρ) (known : W ⊆ K)
    (ready : ∀ e : W, (B e).ready ρ x e.val t)
    (c : Cursor ρ B t ω F) (mem : q ∈ F)
    (first : ∀ j ∈ F, j ≠ q → value x (lastKid ρ q) < value x (lastKid ρ j)) :
    ∀ l ≠ g.idx, ¬ allThree d (n+1) ((B ⟨q.1,g.owner⟩).slots l)
      (value x (lastKid ρ q)) := by
  intro l ne
  apply c.parent ord known ready first mem _ rfl l
  intro eq
  exact ne (g.inj (eq.trans g.slot.symm))

end Descent
end Response.Cube.Ideal.Clock
