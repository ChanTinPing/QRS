module

public import BookSingleSurvivalPrefixMixture
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

/-! Exact conditional four-root centering on the genuine finite
suffix law. A single centered factor drops out identically; the
other partitions remain signed. This identity precedes, and does
not assume, any marked extra-edge estimate. -/
namespace JSP960.TrueFourCycle
open JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators
noncomputable section
variable {W I : Type*} [Fintype I] [DecidableEq I]

def suffixMarginal (D : OutcomeLaw W) (x : W → I → ℝ) (i : I) : ℝ :=
  mean D (fun w => x w i)

def suffixCenteredMoment (D : OutcomeLaw W) (x : W → I → ℝ) (S : Finset I) : ℝ :=
  mean D (fun w => ∏ i ∈ S, (x w i-suffixMarginal D x i))

def suffixPartitionContribution (D : OutcomeLaw W) (x : W → I → ℝ)
    (center : ℝ) (S : Finset I) : ℝ :=
  suffixCenteredMoment D x S * ∏ i ∈ Sᶜ, (suffixMarginal D x i-center)

omit [Fintype I] [DecidableEq I] in
theorem suffix_centered_empty (D : OutcomeLaw W) (x : W → I → ℝ) :
    suffixCenteredMoment D x ∅ = 1 := by
  simpa [suffixCenteredMoment,mean] using D.total

omit [Fintype I] [DecidableEq I] in
theorem suffix_centered_singleton (D : OutcomeLaw W) (x : W → I → ℝ) (i : I) :
    suffixCenteredMoment D x {i} = 0 := by
  simp only [suffixCenteredMoment,Finset.prod_singleton,mean,suffixMarginal,mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,D.total,one_mul,sub_self]

theorem suffix_centered_partition_exact (D : OutcomeLaw W) (x : W → I → ℝ) (center : ℝ) :
    mean D (fun w => ∏ i, (x w i-center)) =
      ∑ S : Finset I, suffixPartitionContribution D x center S := by
  have hExpand (w : W) : (∏ i, (x w i-center)) =
      ∑ S : Finset I, (∏ i ∈ S, (x w i-suffixMarginal D x i)) *
        ∏ i ∈ Sᶜ, (suffixMarginal D x i-center) := by
    simpa only [sub_add_sub_cancel] using
      (Fintype.prod_add
        (fun i => x w i-suffixMarginal D x i)
        (fun i => suffixMarginal D x i-center))
  unfold mean suffixPartitionContribution suffixCenteredMoment
  simp_rw [hExpand,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun S _ => (Finset.sum_mul ..).symm)

theorem suffix_centered_drops_singletons (D : OutcomeLaw W) (x : W → I → ℝ) (center : ℝ) :
    mean D (fun w => ∏ i, (x w i-center)) =
      (∏ i, (suffixMarginal D x i-center)) +
        ∑ S ∈ (Finset.univ : Finset (Finset I)).filter (fun S => 2 ≤ S.card),
          suffixPartitionContribution D x center S := by
  classical
  let Q := (Finset.univ : Finset (Finset I)).filter (fun S => 2 ≤ S.card)
  have hsub : insert (∅ : Finset I) Q ⊆ Finset.univ := Finset.subset_univ _
  have hIgnore (S : Finset I) (_ : S ∈ (Finset.univ : Finset (Finset I)))
      (hS : S ∉ insert (∅ : Finset I) Q) : suffixPartitionContribution D x center S = 0 := by
    have hC : ¬ 2 ≤ S.card := fun h => hS (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have hN : S ≠ ∅ := fun h => hS (h.symm ▸ Finset.mem_insert_self _ _)
    have hP := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hN)
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    simp [suffixPartitionContribution,suffix_centered_singleton]
  rw [suffix_centered_partition_exact D x center,← Finset.sum_subset hsub hIgnore]
  have hQ : (∅ : Finset I) ∉ Q := by simp [Q]
  rw [Finset.sum_insert hQ]
  simp [suffixPartitionContribution,suffix_centered_empty,Q]

def isOppositeRimPair (S : Finset (Fin 4)) : Prop :=
  S = {0,2} ∨ S = {1,3}

instance (S : Finset (Fin 4)) : Decidable (isOppositeRimPair S) := by
  unfold isOppositeRimPair
  infer_instance

def adjacentRimPairs : Finset (Finset (Fin 4)) :=
  Finset.univ.filter fun S => S.card = 2 ∧ ¬ isOppositeRimPair S

def higherOrOppositeRims : Finset (Finset (Fin 4)) :=
  Finset.univ.filter fun S => 3 ≤ S.card ∨ isOppositeRimPair S

theorem exact_c4_conditional_adjacent_remainder (D : OutcomeLaw W) (x : W → Fin 4 → ℝ) (p : ℝ) :
    mean D (fun w => ∏ i, (x w i-p)) =
      (∏ i, (suffixMarginal D x i-p)) +
      (∑ S ∈ adjacentRimPairs, suffixPartitionContribution D x p S) +
      (∑ S ∈ higherOrOppositeRims, suffixPartitionContribution D x p S) := by
  rw [suffix_centered_drops_singletons D x p,add_assoc]
  have hC (S : Finset (Fin 4)) (h : isOppositeRimPair S) : S.card = 2 := by
    rcases h with rfl|rfl <;> decide
  have hDis : Disjoint adjacentRimPairs higherOrOppositeRims := by
    apply Finset.disjoint_left.mpr
    intro S hA hB
    simp only [adjacentRimPairs,higherOrOppositeRims,Finset.mem_filter,Finset.mem_univ,true_and] at hA hB
    rcases hB with h|h
    · omega
    · exact hA.2 h
  have hEq : (Finset.univ : Finset (Finset (Fin 4))).filter (fun S => 2 ≤ S.card) =
      adjacentRimPairs ∪ higherOrOppositeRims := by
    ext S
    simp only [adjacentRimPairs,higherOrOppositeRims,Finset.mem_union,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · intro h
      by_cases he : isOppositeRimPair S
      · exact Or.inr (Or.inr he)
      · by_cases hz : S.card = 2
        · exact Or.inl ⟨hz,he⟩
        · exact Or.inr (Or.inl (by omega))
    · rintro (⟨h,_⟩|(h|h))
      · omega
      · omega
      · exact (hC S h).ge
  rw [hEq,Finset.sum_union hDis]

open JSP960.TerminalInvariants JSP960.RemovalProcess

def terminalRimReadout (T : Finset Offer) (G : Graph) (rim : Fin 4 → Edge)
    (w : SuffixRanks T G) (i : Fin 4) : ℝ :=
  bit (decide (rim i ∈ suffixTerminal T G w))

theorem actual_priority_c4_mixed_partition
    (T : Finset Offer) (G : Graph) (rim : Fin 4 → Edge) (p : ℝ) :
    let x := terminalRimReadout T G rim
    let D := suffixLaw T G
    mean D (fun w => ∏ i, (x w i-p)) =
      (∏ i, (suffixMarginal D x i-p)) +
      (∑ S ∈ adjacentRimPairs, suffixPartitionContribution D x p S) +
      (∑ S ∈ higherOrOppositeRims, suffixPartitionContribution D x p S) :=
  exact_c4_conditional_adjacent_remainder _ _ _

end
end JSP960.TrueFourCycle
