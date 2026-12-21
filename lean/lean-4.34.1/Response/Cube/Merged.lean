module

public import Response.Cube.Tally
public import Response.Cube.SignalsStep
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock
variable {d m n : ℕ} {K W : Finset (Edge d)} {ρ : Ranking K}
    {x : K → ℝ} {t : ℝ} {e : Edge d} {C : Finset (Finset (Edge d))}

structure RowData (d n m : ℕ) where
  slots : (row (subtree d n) m).Ω
  dir : Fin m → Fin d

namespace RowData
variable (b : RowData d n m)

def ready (ρ : Ranking K) (x : K → ℝ) (e : Edge d) (t : ℝ) :=
  (∀ i, b.dir i ≠ e.val.1 ∧ Logged (n:=n) x e (b.dir i) t (b.slots i)) ∧
  (∀ j ≠ e.val.1, candidate ρ e j → ∃ i, b.dir i = j)

def blocked (t : ℝ) (j : Fin d) := ∃ i, b.dir i = j ∧ allThree d n (b.slots i) t

def clearTo (s u : ℝ) := Route.clear (subtree d n) b.slots (min s u)

theorem clear_iff (ord : x ∈ bin t ρ) (he : e ∈ K)
    (h : b.ready ρ x e t) (u : ℝ) :
    b.clearTo (value x e) u ↔ ∀ j ≠ e.val.1, candidate ρ e j →
      value x (lastKid ρ (e,j)) ≤ u → ¬ b.blocked t j := by
  constructor
  · intro ok j ne c v w
    obtain ⟨i,rfl,y⟩ := w
    exact ok i ((signal ord he ne (h.1 i).2 u).mpr ⟨c,v,y⟩)
  · intro ok i y
    obtain ⟨c,v,w⟩ := (signal ord he (h.1 i).1 (h.1 i).2 u).mp y
    exact ok _ (h.1 i).1 c v ⟨i,rfl,w⟩

end RowData

def mergeClear (B : W → RowData d n m) (x : K → ℝ) (u : ℝ) :=
  ∀ e : W, (B e).clearTo (value x e.val) u

def succeeds (B : W → RowData d n m) (t : ℝ) (q : EventSlot d) :=
  ∃ h : q.1 ∈ W, (B ⟨q.1,h⟩).blocked t q.2

variable (B : W → RowData d n m)

theorem merge_iff (ord : x ∈ bin t ρ) (known : W ⊆ K)
    (ready : ∀ e : W, (B e).ready ρ x e.val t) (u : ℝ) :
    mergeClear B x u ↔ ∀ q ∈ agenda ρ W, value x (lastKid ρ q) ≤ u →
      ¬succeeds B t q := by
  constructor
  · intro h q mem le s
    obtain ⟨g,b⟩ := s
    obtain ⟨_,ne,c⟩ := event_mem.mp mem
    let a : W := ⟨q.1,g⟩
    exact ((B a).clear_iff ord (known g) (ready a) u).mp (h a) _ ne c le b
  · intro h e
    apply ((B e).clear_iff ord (known e.property) (ready e) u).mpr
    intro j ne c le b
    exact h (e.val,j) (event_mem.mpr ⟨e.property,ne,c⟩) le ⟨e.property,b⟩

theorem merge_all (ord : x ∈ bin t ρ) (known : W ⊆ K)
    (ready : ∀ e : W, (B e).ready ρ x e.val t) :
    mergeClear B x t ↔ ∀ q ∈ agenda ρ W, ¬succeeds B t q := by
  rw [merge_iff B ord known ready]
  refine ⟨fun h q mem => h q mem ?_,fun h q mem _ => h q mem⟩
  have a := (event_mem.mp mem).2.2.1 (last_mem ρ q)
  rw [agrees _ a]
  exact active_iff.mp ord.1 _

theorem merge_agrees (ord : x ∈ bin t ρ) (known : W ⊆ K)
    (ready : ∀ e : W, (B e).ready ρ x e.val t)
    (complete : ∀ e ∈ W, Complete ρ C e) {ω : Outcome d} (real : transcript K ρ C ω)
    (answer : ∀ q ∈ agenda ρ W, succeeds B t q ↔ kids q ⊆ terminal (normalized ω)) :
    mergeClear B x t ↔ W ⊆ terminal (normalized ω) := by
  rw [merge_all B ord known ready,real_group real known complete]
  exact forall_congr' fun q => forall_congr' fun h => not_congr (answer q h)

end Response.Cube.Ideal.Clock
