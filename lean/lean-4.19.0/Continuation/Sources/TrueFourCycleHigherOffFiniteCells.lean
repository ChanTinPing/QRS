module

public import TrueFourCycleNaturalMeanDecomposition
@[expose] public section

/-! Draft finite rim geometry and active/passive weights for the
higher/opposite OFF remainder. The physical first-extra coloring
supplies a single interaction block to the first lemma. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Classical
noncomputable section

theorem higher_off_has_isolated_root {K : Type*} [DecidableEq K]
    (S C : Finset (Fin 4)) (keys : Fin 4 → Finset K)
    (hS : S∈higherOrOppositeRims) (hC : C.card≤2) (hOpp : ¬isOppositeRimPair C)
    (hSeparate : ∀ i∉C,∀ j, j≠i → Disjoint (keys i) (keys j)) :
    ∃ i∈S,∀ j∈S, j≠i → Disjoint (keys i) (keys j) := by
  have hx : ∃ i∈S, i∉C := by
    by_contra! hSub
    have hSC : S⊆C := fun i hi=>hSub i hi
    have hn := card_le_card hSC
    simp only [higherOrOppositeRims,mem_filter,mem_univ,true_and] at hS
    rcases hS with hLarge|hO
    · omega
    · have h₂ : S.card=2 := by rcases hO with rfl|rfl <;> decide
      have heq : S=C := eq_of_subset_of_card_le hSC (by omega)
      exact hOpp (heq ▸ hO)
  obtain ⟨i,hi,hn⟩ := hx
  exact ⟨i,hi,fun j _ h=>hSeparate i hn j h⟩

theorem higher_off_zero_if_any_active_absent {W : Type*}
    (D : OutcomeLaw W) (x : W → Fin 4 → ℝ) (S live : Finset (Fin 4))
    (hAbsent : ∀ i∉live,∀ w,x w i=0) (hSub : ¬S⊆live) :
    suffixCenteredMoment D x S=0 := by
  have hi : ∃ i∈S, i∉live := by
    by_contra! h
    exact hSub (fun i hi=>h i hi)
  obtain ⟨i,hi,hnot⟩ := hi
  have hM : suffixMarginal D x i=0 := by
    simp [suffixMarginal,mean,hAbsent i hnot]
  unfold suffixCenteredMoment mean
  apply sum_eq_zero
  intro w _
  have hP : (∏ j ∈ S, (x w j-suffixMarginal D x j))=0 :=
    Finset.prod_eq_zero hi (by simp [hM,hAbsent i hnot])
  change D.weight w * (∏ j ∈ S, (x w j-suffixMarginal D x j))=0
  rw [hP,mul_zero]

theorem higher_off_passive_product_bound {W : Type*}
    (D : OutcomeLaw W) (x : W → Fin 4 → ℝ) (S live : Finset (Fin 4)) (p : ℝ)
    (hp : 0≤p ∧ p≤1) (hM : ∀ i,0≤suffixMarginal D x i ∧ suffixMarginal D x i≤1)
    (hAbsent : ∀ i∉live,∀ w,x w i=0) :
    |∏ i ∈ Sᶜ, (suffixMarginal D x i-p)|≤p^((Sᶜ \ live).card) := by
  classical
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ i ∈ Sᶜ, if i∉live then p else 1 := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact abs_nonneg _
      · intro i _
        by_cases hi : i∈live
        · rw [ite_eq_right (not_not.mpr hi)]
          exact abs_le.mpr ⟨by linarith only [(hM i).1,hp.2],
            by linarith only [(hM i).2,hp.1]⟩
        · have hz : suffixMarginal D x i=0 := by
            simp [suffixMarginal,mean,hAbsent i hi]
          simp [hi,hz,abs_of_nonneg hp.1]
    _ = _ := by
      rw [←Finset.prod_filter,Finset.prod_const]
      have h : Sᶜ.filter (fun i=>i∉live)=Sᶜ\live := by ext i; simp
      rw [h]

theorem higher_off_fold_cell_price {W : Type*}
    (D : OutcomeLaw W) (x : W → Fin 4 → ℝ) (live : Finset (Fin 4))
    (p : ℝ) (hp : 0≤p ∧ p≤1) (hM : ∀ i,0≤suffixMarginal D x i ∧ suffixMarginal D x i≤1)
    (hAbsent : ∀ i∉live,∀ w,x w i=0) (Debt : Finset (Fin 4) → ℝ)
    (hDebt : ∀ S∈higherOrOppositeRims, S⊆live → |suffixCenteredMoment D x S|≤Debt S) :
    |∑ S∈higherOrOppositeRims,suffixPartitionContribution D x p S| ≤
      ∑ S∈higherOrOppositeRims, if S⊆live then Debt S*p^((Sᶜ\live).card) else 0 := by
  classical
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro S hS
  by_cases hSub : S⊆live
  · simp only [ite_eq_left hSub,suffixPartitionContribution,abs_mul]
    have h := hDebt S hS hSub
    exact mul_le_mul h (higher_off_passive_product_bound D x S live p hp hM hAbsent)
      (abs_nonneg _) ((abs_nonneg _).trans h)
  · simp [hSub,suffixPartitionContribution,higher_off_zero_if_any_active_absent D x S live hAbsent hSub]

#print axioms higher_off_fold_cell_price
end
end JSP960.TrueFourCycle
