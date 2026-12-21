module

public import Response.Cube.Merged
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock
variable {d m n : ℕ} {K W : Finset (Edge d)} {ρ : Ranking K}
    {x : K → ℝ} {t : ℝ} {C : Finset (Finset (Edge d))}
    {ω : Outcome d} {B : W → RowData d n m}
    {F : Finset (EventSlot d)} {q : EventSlot d}

/-- A cursor is the set of untested candidate events. Every discarded
candidate has a failed blocking test on both sides. -/
structure Cursor (ρ : Ranking K) (B : W → RowData d n m) (t : ℝ) (ω : Outcome d)
    (F : Finset (EventSlot d)) : Prop where
  sub : F ⊆ agenda ρ W
  failed : ∀ q ∈ agenda ρ W, q ∉ F →
    ¬succeeds B t q ∧ ¬kids q ⊆ terminal (normalized ω)

namespace Cursor

theorem start (ρ : Ranking K) (B : W → RowData d n m) (t : ℝ) (ω : Outcome d) :
    Cursor ρ B t ω (agenda ρ W) :=
  ⟨Finset.Subset.rfl,fun _ h no => False.elim (no h)⟩

theorem advance (c : Cursor ρ B t ω F)
    (fail : ¬succeeds B t q) (no : ¬kids q ⊆ terminal (normalized ω)) :
    Cursor ρ B t ω (F.erase q) := by
  refine ⟨(Finset.erase_subset _ _).trans c.sub,?_⟩
  intro f mem gone
  by_cases h : f = q
  · subst f
    exact ⟨fail,no⟩
  · exact c.failed f mem (fun hf => gone (Finset.mem_erase.mpr ⟨h,hf⟩))

theorem resolved (c : Cursor ρ B t ω F)
    (ord : x ∈ bin t ρ) (known : W ⊆ K)
    (ready : ∀ e : W, (B e).ready ρ x e.val t)
    (complete : ∀ e ∈ W, Complete ρ C e) (real : transcript K ρ C ω)
    (empty : F = ∅) : mergeClear B x t ∧ W ⊆ terminal (normalized ω) := by
  subst F
  rw [merge_all B ord known ready,real_group real known complete]
  exact ⟨fun q h => (c.failed _ h (Finset.notMem_empty q)).1,
    fun q h => (c.failed _ h (Finset.notMem_empty q)).2⟩

theorem blocked (c : Cursor ρ B t ω F) (mem : q ∈ F)
    (ord : x ∈ bin t ρ) (known : W ⊆ K)
    (ready : ∀ e : W, (B e).ready ρ x e.val t)
    (complete : ∀ e ∈ W, Complete ρ C e) (real : transcript K ρ C ω)
    (ok : succeeds B t q) (yes : kids q ⊆ terminal (normalized ω)) :
    ¬mergeClear B x t ∧ ¬W ⊆ terminal (normalized ω) := by
  rw [merge_all B ord known ready,real_group real known complete]
  exact ⟨fun h => h _ (c.sub mem) ok,fun h => h _ (c.sub mem) yes⟩

theorem prior (c : Cursor ρ B t ω F)
    (first : ∀ j ∈ F, j ≠ q → value x (lastKid ρ q) < value x (lastKid ρ j))
    {j : EventSlot d} (mem : j ∈ agenda ρ W) (ne : j ≠ q)
    (le : value x (lastKid ρ j) ≤ value x (lastKid ρ q)) :
    ¬succeeds B t j :=
  (c.failed _ mem (fun h => not_lt.mpr le (first _ h ne))).1

theorem sibling (c : Cursor ρ B t ω F)
    (ord : x ∈ bin t ρ) (known : W ⊆ K)
    (ready : ∀ e : W, (B e).ready ρ x e.val t)
    (first : ∀ j ∈ F, j ≠ q → value x (lastKid ρ q) < value x (lastKid ρ j))
    (e : W) (ne : e.val ≠ q.1) :
    (B e).clearTo (value x e.val) (value x (lastKid ρ q)) := by
  apply ((B e).clear_iff ord (known e.property) (ready e) _).mpr
  intro j hj can le success
  apply c.prior first (j:=(e.val,j)) (event_mem.mpr ⟨e.property,hj,can⟩)
    (fun eq => ne (congrArg Prod.fst eq)) le
  exact ⟨e.property,success⟩

theorem parent (c : Cursor ρ B t ω F)
    (ord : x ∈ bin t ρ) (known : W ⊆ K)
    (ready : ∀ e : W, (B e).ready ρ x e.val t)
    (first : ∀ j ∈ F, j ≠ q → value x (lastKid ρ q) < value x (lastKid ρ j))
    (mem : q ∈ F) (e : W) (owner : e.val = q.1)
    (i : Fin m) (ne : (B e).dir i ≠ q.2) :
    ¬allThree d n ((B e).slots i) (value x (lastKid ρ q)) := by
  intro all
  have less := (child_time ord.2 (c.sub mem) known).2
  rw [← owner] at less
  obtain ⟨proper,log⟩ := (ready e).1 i
  have full := signal ord (known e.property) proper log (value x (lastKid ρ q))
  rw [min_eq_right less.le] at full
  obtain ⟨can,le,solid⟩ := full.mp all
  apply c.prior first (j:=(e.val,(B e).dir i)) (event_mem.mpr ⟨e.property,proper,can⟩)
    (fun eq => ne (congrArg Prod.snd eq)) le
  exact ⟨e.property,i,rfl,solid⟩

end Cursor
end Response.Cube.Ideal.Clock
