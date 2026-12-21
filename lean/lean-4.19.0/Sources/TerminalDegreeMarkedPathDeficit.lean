module

public import BookSingleSurvivalShortCodeHit
@[expose] public section

/-!
# Rooted scale for a single path with one prescribed terminal label

The designated birth label is frozen as a root. In the long suffix,
taking every extra backward parent for the marked birth and every
retained free birth would force the entire suffix via the immediate
predecessor chain. Thus a proper free subset loses at least one edge.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset

theorem proper_suffix_has_missing_predecessor
    (L : ℕ) (F : Finset ℕ) (hF : F⊆range L) (hProper : F≠range L) :
    ∃ j∈insert L F,0<j ∧ j-1∉F := by
  classical
  let M := range L\F
  have hm : M.Nonempty := by
    obtain ⟨j,hj,hNot⟩:=not_subset.mp (fun hs=>hProper (Subset.antisymm hF hs))
    exact ⟨j,mem_sdiff.mpr ⟨hj,hNot⟩⟩
  let i := M.max' hm
  have hi := mem_sdiff.mp (M.max'_mem hm)
  have hiL := mem_range.mp hi.1
  have hI : i+1∈insert L F := by
    by_cases he : i+1=L
    · simp [he]
    · apply mem_insert_of_mem
      by_contra h
      have hM : i+1∈M := mem_sdiff.mpr ⟨mem_range.mpr (by omega),h⟩
      have hLe := M.le_max' _ hM
      exact (Nat.not_succ_le_self i) hLe
  refine ⟨i+1,hI,by omega,?_⟩
  simpa only [Nat.add_sub_cancel] using hi.2

/-- Every nonempty short marked path subtemplate gains the missing
first edge of the ancestral chain, before counting the marked root. -/
theorem short_rooted_birth_deficit
    (F : Finset ℕ) (hF : F.Nonempty) (b : ℕ→ℕ)
    (hB : ∀ i∈F,b i≤2)
    (hFirst : b (F.min' hF)≤1) :
    (∑ i∈F,b i)≤2*F.card-1 := by
  classical
  let i := F.min' hF
  have hi : i∈F := F.min'_mem hF
  have hc : (F.erase i).card+1=F.card := card_erase_add_one hi
  have hsum : (∑ j∈F.erase i,b j)≤2*(F.erase i).card := by
    calc
      _≤∑ j∈F.erase i,2 := sum_le_sum (fun j hj=>hB j (mem_erase.mp hj).2)
      _=_ := by simp [mul_comm]
  have hBreak := sum_erase_add (s:=F) (f:=b) hi
  change b i≤1 at hFirst
  omega

theorem long_marked_suffix_birth_deficit
    (L : ℕ) (F : Finset ℕ) (hF : F⊆range L) (hProper : F≠range L)
    (b : ℕ→ℕ) (δ : ℕ) (hδ : δ≤1)
    (hB : ∀ i∈F,b i≤2)
    (hTail : b L≤2-δ)
    (hDrop : ∀ i∈F,0 < i → i-1 ∉ F → b i≤1)
    (hDropMarked : 0 < L → L-1 ∉ F → b L≤1-δ) :
    (∑ i∈F,b i)+b L≤2*F.card+1-δ := by
  classical
  obtain ⟨i,hi,hi0,hiPrev⟩:=proper_suffix_has_missing_predecessor L F hF hProper
  rcases mem_insert.mp hi with rfl|hi
  · have hsum : (∑ j∈F,b j)≤2*F.card :=
      (sum_le_sum (fun j hj=>hB j hj)).trans_eq (by simp [mul_comm])
    have hX := hDropMarked hi0 hiPrev
    omega
  · have hi' : b i≤1:=hDrop i hi hi0 hiPrev
    have hc : (F.erase i).card+1=F.card := card_erase_add_one hi
    have hsum : (∑ j∈F.erase i,b j)≤2*(F.erase i).card :=
      (sum_le_sum (fun j hj=>hB j (mem_erase.mp hj).2)).trans_eq (by simp [mul_comm])
    have hBreak := sum_erase_add (s:=F) (f:=b) hi
    omega

#print axioms proper_suffix_has_missing_predecessor
#print axioms short_rooted_birth_deficit
#print axioms long_marked_suffix_birth_deficit
end JSP960.TerminalDegreeAdaptive
