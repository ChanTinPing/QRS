module

public import Response.Regular.WarningMiddle
public import Response.Regular.UniformNear
@[expose] public section

open Finset Real Filter Topology Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular

variable {V I : Type} [Fintype V] [Fintype I] {k : ℕ}

abbrev CentresMap (I V : Type) (k : ℕ) := Messages I k → V → Option (Fin k)

def hardMatrix (H : CentresMap I V k) (p : Messages I k × Messages I k) :=
  hardOverlap k (H p.1) (H p.2)

def lowPairs (u : Finset (Messages I k)) (H : CentresMap I V k) (δ : ℝ) :=
  (u ×ˢ u).filter fun p => ∀ i j, hardMatrix H p i j ≤ 5*δ

def middlePairs (u : Finset (Messages I k)) (H : CentresMap I V k) (δ : ℝ) :=
  (u ×ˢ u).filter fun p => MiddleCase (5*δ) (hardMatrix H p)

def nearPairs (u : Finset (Messages I k)) (H : CentresMap I V k) (δ : ℝ) :=
  (u ×ˢ u).filter fun p => RowNear δ (hardMatrix H p)

theorem split_pairs (u : Finset (Messages I k)) (H : CentresMap I V k) (δ : ℝ) :
    (u.card:ℝ)^2 ≤ (lowPairs u H δ).card +
      ((nearPairs u H δ).card:ℝ) + (middlePairs u H δ).card := by
  have sub : u ×ˢ u ⊆ (lowPairs u H δ ∪ nearPairs u H δ) ∪ middlePairs u H δ := by
    intro p hp
    by_cases h : ∀ i j, hardMatrix H p i j ≤ 5*δ
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩))
    push Not at h
    obtain ⟨i,j,h⟩ := h
    by_cases m : RowNear δ (hardMatrix H p)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,m⟩))
    unfold RowNear at m
    push Not at m
    exact mem_union_right _ (mem_filter.mpr ⟨hp,⟨i,j,h.le⟩,m⟩)
  have e := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_product,← sq] at e
  exact_mod_cast e

end Response.Regular
