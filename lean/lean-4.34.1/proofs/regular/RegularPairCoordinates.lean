module

public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

/-! Represent a fixed-point-free involution by its pairs and one endpoint
bit, choosing the lower of the two finite ranks as representative. -/
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit

theorem exists_pair_coordinates {U : Type} [Fintype U]
    (τ : U → U) (turn : Function.Involutive τ) (free : ∀ s, τ s ≠ s) :
    ∃ (A : Type) (φ : A × Bool ≃ U), ∀ a b, τ (φ (a,b)) = φ (a,!b) := by
  let rank := Fintype.equivFin U
  let A := {s : U // rank s < rank (τ s)}
  let assemble (z : A × Bool) : U := if z.2 then τ z.1.val else z.1.val
  have different (s : U) : rank s ≠ rank (τ s) :=
    fun h => free s (rank.injective h).symm
  have other (s : U) (h : ¬ rank s < rank (τ s)) : rank (τ s) < rank (τ (τ s)) := by
    rw [turn]
    exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (different s))
  let separate (s : U) : A × Bool :=
    if h : rank s < rank (τ s) then (⟨s,h⟩,false) else (⟨τ s,other s h⟩,true)
  have left (z : A × Bool) : separate (assemble z) = z := by
    obtain ⟨⟨s,hs⟩,b⟩ := z
    have hn : ¬ rank (τ s) < rank (τ (τ s)) := by rw [turn]; exact not_lt_of_ge hs.le
    cases b
    · simp [assemble, separate, hs]
    · simp [assemble, separate, hn]
      exact Subtype.ext (turn s)
  have right (s : U) : assemble (separate s) = s := by
    by_cases h : rank s < rank (τ s)
    · simp [assemble, separate, h]
    · simpa [assemble, separate, h] using turn s
  refine ⟨A, ⟨assemble,separate,left,right⟩, ?_⟩
  intro a b
  cases b
  · simp [assemble]
  · exact turn a.val

end Response.Regular.PairingLimit
