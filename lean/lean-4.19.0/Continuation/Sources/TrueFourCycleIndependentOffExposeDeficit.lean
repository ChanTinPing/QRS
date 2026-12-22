module

public import TrueFourCycleIndependentOffSectorPartition
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical
noncomputable section

/-- A repeated label among fixed formal endpoints cannot be erased
by adding other births. This version needs no history-order choice. -/
theorem off_exposing_deficit_monotone {A B : Type*} (φ : A → B)
    (S P : Finset A) (hSP : S ⊆ P) :
    S.card-(S.image φ).card ≤ P.card-(P.image φ).card := by
  have hSet : S ∪ (P \ S) = P := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (hx|hx)
      · exact hSP hx
      · exact hx.1
    · intro hx
      by_cases h : x∈S
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩
  have hIm : (P.image φ).card ≤ (S.image φ).card+(P \ S).card := by
    calc
      _ = ((S.image φ) ∪ ((P \ S).image φ)).card := by
        rw [←Finset.image_union,hSet]
      _ ≤ (S.image φ).card+((P \ S).image φ).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left Finset.card_image_le _
  rw [Finset.card_sdiff_of_subset hSP] at hIm
  have hCard := Finset.card_le_card hSP
  omega

/-- The common physical type restricts four formal rails to three
real vertex labels, and to two when the actual focuses are equal. -/
theorem off_exposing_force_disjoint_repeat {A B : Type*} (φ : A → B)
    (S P : Finset A) (R : Finset B) (hSP : S ⊆ P)
    (hFour : S.card=4) (hR : S.image φ ⊆ R) (hThree : R.card≤3) :
    1≤P.card-(P.image φ).card := by
  have hS := (Finset.card_le_card hR).trans hThree
  have hD := off_exposing_deficit_monotone φ S P hSP
  omega

theorem off_exposing_force_equal_disjoint_two {A B : Type*} (φ : A → B)
    (S P : Finset A) (R : Finset B) (hSP : S ⊆ P)
    (hFour : S.card=4) (hR : S.image φ ⊆ R) (hTwo : R.card≤2) :
    2≤P.card-(P.image φ).card := by
  have hS := (Finset.card_le_card hR).trans hTwo
  have hD := off_exposing_deficit_monotone φ S P hSP
  omega

theorem off_exposing_force_equal_shared_one {A B : Type*} (φ : A → B)
    (S P : Finset A) (R : Finset B) (hSP : S ⊆ P)
    (hFormal : S.card=3) (hR : S.image φ ⊆ R) (hTwo : R.card≤2) :
    1≤P.card-(P.image φ).card := by
  have hS := (Finset.card_le_card hR).trans hTwo
  have hD := off_exposing_deficit_monotone φ S P hSP
  omega

end
end JSP960.TrueFourCycle
