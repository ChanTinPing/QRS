module

public import CriticalQueryFixedSampleTrace
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

/-!
# Full joint multivariate hypergeometric kernel for the fixed-size query

A finite mark function assigns each host label one category, including one
unused category for the unqueried part of the population. The joint marked
offspring kernel has the usual product of binomial coefficients, with no
conditional independence asserted among its bins.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V J : Type*} [DecidableEq V] [Fintype J] [DecidableEq J]

def colorClass (color : V → J) (U : Finset V) (j : J) : Finset V :=
  U.filter (fun z => color z = j)

def colorSlice (color : V → J) (U : Finset V) (k : ℕ) (hist : J → ℕ) :
    Finset (Finset V) :=
  (U.powersetCard k).filter (fun S => ∀ j, (colorClass color S j).card = hist j)

omit [DecidableEq V] in
theorem mem_colorSlice {color : V → J} {U S : Finset V} {k : ℕ} {hist : J → ℕ} :
    S ∈ colorSlice color U k hist ↔
      S ⊆ U ∧ S.card = k ∧ (∀ j, (colorClass color S j).card = hist j) := by
  simp [colorSlice, and_assoc]

omit [DecidableEq V] in
theorem sum_colorClass_card (color : V → J) (S : Finset V) :
    ∑ j, (colorClass color S j).card = S.card := by
  exact (card_eq_sum_card_fiberwise (f := color) (t := univ)
    (fun _ _ => mem_univ _)).symm

/-- Constraining the histogram is exactly splitting into independent choices
within each category, after the counts themselves are fixed. -/
def colorSliceEquiv (color : V → J) (U : Finset V) (k : ℕ) (hist : J → ℕ)
    (hk : ∑ j, hist j = k) :
    {S // S ∈ colorSlice color U k hist} ≃
      ((j : J) → {T // T ∈ (colorClass color U j).powersetCard (hist j)}) := by
  classical
  let pieces := fun (t : (j : J) → {T // T ∈ (colorClass color U j).powersetCard (hist j)}) =>
    (univ : Finset J).biUnion (fun j => (t j).1)
  have hClass (t : (j : J) → {T // T ∈ (colorClass color U j).powersetCard (hist j)}) (j : J) :
      colorClass color (pieces t) j = (t j).1 := by
    ext x
    simp only [colorClass, pieces, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi⟩, hc⟩
      have hx := (mem_filter.mp ((mem_powersetCard.mp (t i).2).1 hi)).2
      have hie : i = j := hx.symm.trans hc
      rw [← hie]
      exact hi
    · intro h
      exact ⟨⟨j,h⟩,(mem_filter.mp ((mem_powersetCard.mp (t j).2).1 h)).2⟩
  refine
    { toFun := fun S j => ⟨colorClass color S.1 j, ?_⟩
      invFun := fun t => ⟨pieces t, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact mem_powersetCard.mpr ⟨filter_subset_filter _ (mem_colorSlice.mp S.2).1,
      (mem_colorSlice.mp S.2).2.2 j⟩
  · apply mem_colorSlice.mpr
    have hc : ∀ j, (colorClass color (pieces t) j).card = hist j := by
      intro j
      rw [hClass]
      exact (mem_powersetCard.mp (t j).2).2
    refine ⟨?_,?_,hc⟩
    · intro x hx
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp ((mem_powersetCard.mp (t i).2).1 hi)).1
    · rw [← sum_colorClass_card color, ← hk]
      exact sum_congr rfl (fun j _ => hc j)
  · intro S
    apply Subtype.ext
    ext x
    simp only [pieces, mem_biUnion, mem_univ, true_and, colorClass, mem_filter]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨color x, h, rfl⟩⟩
  · intro t
    funext j
    apply Subtype.ext
    exact hClass t j

/-- Joint probability numerator for every histogram with the right quota. -/
theorem card_colorSlice (color : V → J) (U : Finset V) (k : ℕ) (hist : J → ℕ)
    (hk : ∑ j, hist j = k) :
    (colorSlice color U k hist).card =
      ∏ j, (colorClass color U j).card.choose (hist j) := by
  classical
  have h := Fintype.card_congr (colorSliceEquiv color U k hist hk)
  simpa only [Fintype.card_pi, Fintype.card_coe, card_powersetCard] using h

/-- The same labeled sample measure is used for every possible histogram. -/
theorem colorSlice_probability (color : V → J) (U : Finset V) (k : ℕ) (hist : J → ℕ)
    (hk : ∑ j, hist j = k) :
    sliceMean U k (fun S => if ∀ j, (colorClass color S j).card = hist j then 1 else 0) =
      ((∏ j, (colorClass color U j).card.choose (hist j) : ℕ) : ℝ) /
        U.card.choose k := by
  unfold sliceMean
  rw [← sum_filter, ← colorSlice]
  simp only [sum_const, nsmul_eq_mul, mul_one, card_colorSlice color U k hist hk, card_powersetCard]

#print axioms colorSliceEquiv
#print axioms colorSlice_probability
end JSP960.CriticalQuery.FixedSample

