module

public import ZigzagRetainedPair
public import Response.Zigzag.Slots
@[expose] public section

/-! A third label requires every pair touching a vertex outside the two
seeds, and every pair between the exclusive sides of those seeds. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

variable {n b : ℕ}

def seedOutside (s t u : Label n b) : Block n := u.val \ (s.val ∪ t.val)

def seedLeft (s t u : Label n b) : Block n := u.val ∩ (s.val \ t.val)

def seedRight (s t u : Label n b) : Block n := u.val ∩ (t.val \ s.val)

def thirdPairs (s t u : Label n b) : ER.Edges n :=
  inside u.val \ (inside s.val ∪ inside t.val)

private theorem crossPairs_card {A B : Block n} (dis : Disjoint A B) :
    (inside (A ∪ B) \ (inside A ∪ inside B)).card = A.card*B.card := by
  have sub : inside A ∪ inside B ⊆ inside (A ∪ B) := union_subset
    (smaller subset_union_left) (smaller subset_union_right)
  have dp : Disjoint (inside A) (inside B) := by
    refine disjoint_left.mpr fun e he hf => disjoint_left.mp dis
      (mem_product.mp (mem_filter.mp he).1).1 (mem_product.mp (mem_filter.mp hf).1).1
  have c := card_sdiff_add_card_inter (inside (A ∪ B)) (inside A ∪ inside B)
  rw [inter_eq_right.mpr sub,card_union_of_disjoint dp,inside_size,inside_size,inside_size,
    card_union_of_disjoint dis] at c
  apply Nat.cast_injective (R:=ℝ)
  have c' := congrArg (fun m : ℕ => (m:ℝ)) c
  push_cast at c' ⊢
  simp only [Nat.cast_choose_two,Nat.cast_add] at c'
  nlinarith only [c']

/-- Equation VII §2's two-seed pair cost before allowing a retained
third label to use one of the additional forced pairs. -/
theorem thirdPairs_lower (s t u : Label n b) :
    b.choose 2 - (b-(seedOutside s t u).card).choose 2 +
      (seedLeft s t u).card*(seedRight s t u).card ≤ (thirdPairs s t u).card := by
  let V := s.val ∪ t.val
  let C := u.val ∩ V
  let A := seedLeft s t u
  let B := seedRight s t u
  let F := inside u.val \ inside C
  let E := inside (A ∪ B) \ (inside A ∪ inside B)
  have as : A ⊆ C := by
    intro x h
    have h := mem_inter.mp h
    exact mem_inter.mpr ⟨h.1,mem_union_left _ (mem_sdiff.mp h.2).1⟩
  have bs : B ⊆ C := by
    intro x h
    have h := mem_inter.mp h
    exact mem_inter.mpr ⟨h.1,mem_union_right _ (mem_sdiff.mp h.2).1⟩
  have disAB : Disjoint A B := disjoint_left.mpr fun x ha hb =>
    (mem_sdiff.mp (mem_inter.mp ha).2).2 (mem_sdiff.mp (mem_inter.mp hb).2).1
  have cs : C ⊆ u.val := inter_subset_left
  have eC : E ⊆ inside C := sdiff_subset.trans (smaller (union_subset as bs))
  have eu : E ⊆ inside u.val := eC.trans (smaller cs)
  have AC : (A ∪ B) ∩ s.val = A := by
    ext x
    simp only [A,B,seedLeft,seedRight,mem_inter,mem_union,mem_sdiff]
    tauto
  have BC : (A ∪ B) ∩ t.val = B := by
    ext x
    simp only [A,B,seedLeft,seedRight,mem_inter,mem_union,mem_sdiff]
    tauto
  have eSub : E ⊆ thirdPairs s t u := by
    intro e he
    refine mem_sdiff.mpr ⟨eu he,fun hh => ?_⟩
    apply (mem_sdiff.mp he).2
    have ha := (mem_sdiff.mp he).1
    rcases mem_union.mp hh with h|h
    · have h' := mem_inter.mpr ⟨ha,h⟩
      rw [← inside_inter,AC] at h'
      exact mem_union_left _ h'
    · have h' := mem_inter.mpr ⟨ha,h⟩
      rw [← inside_inter,BC] at h'
      exact mem_union_right _ h'
  have fSub : F ⊆ thirdPairs s t u := by
    intro e he
    obtain ⟨hu,hc⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨hu,fun h => hc ?_⟩
    have hV : e ∈ inside V := (mem_union.mp h).elim
      (fun he => smaller subset_union_left he) (fun he => smaller subset_union_right he)
    rw [inside_inter]
    exact mem_inter.mpr ⟨hu,hV⟩
  have fd : Disjoint F E := disjoint_left.mpr fun e hf he => (mem_sdiff.mp hf).2 (eC he)
  have cc : C.card = b-(seedOutside s t u).card := by
    have c := card_sdiff_add_card_inter u.val V
    change (seedOutside s t u).card + C.card = u.val.card at c
    rw [(mem_powersetCard.mp u.property).2] at c
    omega
  have fc : F.card = b.choose 2 - (b-(seedOutside s t u).card).choose 2 := by
    rw [card_sdiff_of_subset (smaller cs),inside_size,inside_size,(mem_powersetCard.mp u.property).2,cc]
  have ce := crossPairs_card disAB
  have hull := card_le_card (union_subset fSub eSub)
  rw [card_union_of_disjoint fd,fc,ce] at hull
  exact hull

theorem thirdPairs_retained_lower (R : ER.Edges n) {s t u : Label n b} (hu : retained R u) :
    b.choose 2 - (b-(seedOutside s t u).card).choose 2 +
      (seedLeft s t u).card*(seedRight s t u).card ≤
      ((thirdPairs s t u) \ R).card + 1 := by
  refine (thirdPairs_lower s t u).trans ?_
  have h := card_sdiff_add_card_inter (thirdPairs s t u) R
  have cut : (thirdPairs s t u ∩ R).card ≤ 1 :=
    (card_le_card (inter_subset_inter sdiff_subset Subset.rfl)).trans hu
  omega

end Response.Zigzag.Replica.FibreRepair
