module

public import CriticalQueryFixedSampleMarkedLaw
public import CriticalQueryFixedSampleMoments
@[expose] public section

/-!
# Deterministic raw-to-single surplus budget for actual terminal batches
The incoming population rate multiplies these literal count identities.
Old-exposure and multiple-endpoint errors are charged once after summing all
bins, not once per bin. The only remaining probability input for this step
is the pathwise estimate on the whole raw-minus-any-positive sum.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V J : Type*} [DecidableEq V] [Fintype J] [DecidableEq J]
noncomputable section

def rawBin (G : SimpleGraph V) [DecidableRel G.Adj]
    (C old : Finset V) (bin : V → J) (j : J) : ℕ :=
  ∑ z ∈ C, (colorClass bin (hostHits G z old) j).card

omit [DecidableEq V] in
theorem rawBin_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (C old : Finset V) (bin : V → J) :
    ∑ j, rawBin G C old bin j = ∑ z ∈ C, (hostHits G z old).card := by
  unfold rawBin
  rw [sum_comm]
  exact sum_congr rfl (fun z _ => sum_colorClass_card bin _)

omit [Fintype J] [DecidableEq V] in
theorem singleMarked_card_le_rawBin (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (U C old : Finset V) (bin : V → J) (j : J) (hC : hostHits G x U ⊆ C) :
    (singleMarked G x U old bin j).card ≤ rawBin G C old bin j := by
  classical
  unfold rawBin
  have hS : singleMarked G x U old bin j ⊆ C := (filter_subset _ _).trans hC
  calc
    _ ≤ ∑ z ∈ singleMarked G x U old bin j, (colorClass bin (hostHits G z old) j).card := by
      have hP : ∀ z ∈ singleMarked G x U old bin j,
          1 ≤ (colorClass bin (hostHits G z old) j).card := by
        intro z hz
        obtain ⟨y,hy,he⟩ := mem_image.mp (mem_filter.mp hz).2.2
        exact one_le_card.mpr ⟨y,mem_filter.mpr ⟨hy,he⟩⟩
      simpa using sum_le_sum hP
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)

omit [DecidableEq V] in
theorem singleMarked_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (U old : Finset V) (bin : V → J) :
    ∑ j, (singleMarked G x U old bin j).card =
      ((hostHits G x U).filter (fun z => (hostHits G z old).card = 1)).card := by
  classical
  let A := (hostHits G x U).filter (fun z => (hostHits G z old).card = 1)
  have hc (j : J) : singleMarked G x U old bin j =
      A.filter (fun z => markedColor G x old bin z = some (some j)) := by
    rw [← colorClass_markedColor G x U old bin j]
    ext z
    simp only [colorClass, A,mem_filter]
    constructor
    · rintro ⟨hzU,hcol⟩
      have he : G.Adj x z := by
        by_contra hn
        simp [markedColor,hn] at hcol
      have hz : (hostHits G z old).card = 1 := by
        by_contra hn
        simp [markedColor,he,hn] at hcol
      exact ⟨⟨mem_filter.mpr ⟨hzU,he⟩,hz⟩,hcol⟩
    · rintro ⟨⟨hzU,_⟩,hcol⟩
      exact ⟨(mem_filter.mp hzU).1,hcol⟩
  simp only [hc,card_filter]
  rw [sum_comm]
  have he (z : V) (hz : z ∈ A) :
      (∑ j : J, if markedColor G x old bin z = some (some j) then (1 : ℕ) else 0) = 1 := by
    have hh := (mem_filter.mp hz).2
    have ha := (mem_filter.mp (mem_filter.mp hz).1).2
    simp only [markedColor, ha, if_true, hh,dif_pos,Option.some.injEq]
    simp
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]
  exact card_filter (fun z => (hostHits G z old).card = 1) (hostHits G x U)

theorem clip_budget_all_bins (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (C U old : Finset V) (bin : V → J) (hC : hostHits G x U ⊆ C) :
    ∑ j, (rawBin G C old bin j - (singleMarked G x U old bin j).card) ≤
      2*((∑ z ∈ C, (hostHits G z old).card) -
        ((hostHits G x U).filter (fun z => 1 ≤ (hostHits G z old).card)).card) := by
  have hsingle := clip_budget C (hostHits G x U) (fun z => (hostHits G z old).card) hC
  dsimp only at hsingle
  have hsum (j : J) : (rawBin G C old bin j - (singleMarked G x U old bin j).card) +
        (singleMarked G x U old bin j).card = rawBin G C old bin j :=
    Nat.sub_add_cancel (singleMarked_card_le_rawBin G x U C old bin j hC)
  have hsub : (∑ j, (rawBin G C old bin j - (singleMarked G x U old bin j).card)) +
      (∑ j, (singleMarked G x U old bin j).card) = ∑ j, rawBin G C old bin j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun j _ => hsum j)
  rw [rawBin_sum, singleMarked_sum] at hsub
  omega

#print axioms rawBin_sum
#print axioms clip_budget_all_bins
end
end JSP960.CriticalQuery.FixedSample

