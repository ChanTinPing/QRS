module

public import CriticalQueryTrueResidualForestChordActualAliasFull
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

/-- Replacing the right slot of a chosen pair with a new label preserves
distinctness. The new support has not grown: the discarded slot is
deleted. -/
theorem forest_pair_replace_one_slot (J : List I) (tag : I) (hTag : tag∈J)
    (i j : I→V) (M : Finset V) (z : V)
    (hM : ∀ x∈J,∀ s,forestPairSlots i j x s∈M) (hz : z∉M)
    (hDistinct : ∀ x∈J,∀ s,∀ y∈J,∀ t,(x,s)≠(y,t) →
      forestPairSlots i j x s≠forestPairSlots i j y t) :
    let N := insert z (M.erase (j tag))
    let j' := Function.update j tag z
    N.card≤M.card ∧
    (∀ x∈J,∀ s,forestPairSlots i j' x s∈N) ∧
    (∀ x∈J,∀ s,∀ y∈J,∀ t,(x,s)≠(y,t) →
      forestPairSlots i j' x s≠forestPairSlots i j' y t) := by
  classical
  dsimp only
  have hb : j tag∈M := hM tag hTag true
  let N := insert z (M.erase (j tag))
  let j' := Function.update j tag z
  have hSame (x : I) (s : Bool) :
      forestPairSlots i j' x s =
        if (x,s)=(tag,true) then z else forestPairSlots i j x s := by
    cases s <;> by_cases h : x=tag <;> simp [forestPairSlots,j',h,Function.update_of_ne]
  have hpos : 0<M.card := card_pos.mpr ⟨j tag,hb⟩
  refine ⟨(card_insert_le _ _).trans (by rw [card_erase_of_mem hb]; omega), ?_, ?_⟩
  · intro x hx s
    change forestPairSlots i j' x s∈N
    rw [hSame]
    split
    · exact mem_insert_self _ _
    · rename_i h
      exact mem_insert_of_mem (mem_erase.mpr ⟨hDistinct x hx s tag hTag true h,hM x hx s⟩)
  · intro x hx s y hy t hn
    change forestPairSlots i j' x s≠forestPairSlots i j' y t
    rw [hSame,hSame]
    by_cases hx' : (x,s)=(tag,true) <;> by_cases hy' : (y,t)=(tag,true)
    · exact False.elim (hn (hx'.trans hy'.symm))
    · simp only [hx',hy',ite_true,ite_false]
      exact fun h=>hz (h ▸ hM y hy t)
    · simp only [hx',hy',ite_true,ite_false]
      exact fun h=>hz (h ▸ hM x hx s)
    · simp only [hx',hy',ite_false]
      exact hDistinct x hx s y hy t hn
end
end JSP960.CriticalQuery.FixedSample
