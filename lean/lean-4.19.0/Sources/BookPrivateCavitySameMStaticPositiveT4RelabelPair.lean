module

public import BookPrivateCavitySameMStaticPositiveT4RelabelRank
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open Finset JSP960.BookJointSurvival.Timeline
noncomputable section

theorem t4_swap_preserves_range (n a b : ℕ) (ha : a<n) (hb : b<n) (x : ℕ) :
    x<n ↔ Equiv.swap a b x<n := by
  by_cases hx : x=a
  · subst x
    simp [ha,hb]
  by_cases hy : x=b
  · subst x
    simp [ha,hb]
  · rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem t4_singleton_mass_constant (n x y a b : ℕ)
    (hx : x<n) (hy : y<n) (ha : a<n) (hb : b<n) (hxy : x≠y) (hab : a≠b) :
    t4OriginalPositive n {edge x y} = t4OriginalPositive n {edge a b} := by
  let s := Equiv.swap x a
  have hs : s x=a := Equiv.swap_apply_left _ _
  have hR := t4_swap_preserves_range n x a hx ha
  have hya : s y≠a := by
    intro hh
    exact hxy ((s.injective (hh.trans hs.symm)).symm)
  have hy' : s y<n := (hR y).mp hy
  let r := Equiv.swap (s y) b
  let σ := s.trans r
  have hσ (z : ℕ) : z<n ↔ σ z<n :=
    (hR z).trans (t4_swap_preserves_range n (s y) b hy' hb (s z))
  have hσx : σ x=a := by
    change r (s x)=a
    rw [hs]
    exact Equiv.swap_apply_of_ne_of_ne hya.symm hab
  have hσy : σ y=b := Equiv.swap_apply_left _ _
  rw [t4_original_single_relabel n σ hσ x y,hσx,hσy]
theorem t4_original_sum_singletons (n : ℕ) :
    (∑ e ∈ physicalCompleteEdges n,t4OriginalPositive n {e}) =
      JSP960.BookSingleSurvival.PrefixMixture.mean (actualRankLaw (physicalCompleteOffers n))
        (fun r=>((actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r).length:ℝ)) := by
  classical
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let A := fun r => actualRankTerminal T G r
  have hV (r : ActualRank T) : (A r).toFinset⊆physicalCompleteEdges n := by
    intro e he
    exact mem_toList.mp (mem_of_mem_scan _ G (List.mem_toFinset.mp he))
  have hN (r : ActualRank T) : (A r).Nodup := scan_nodup _ G (Finset.nodup_toList _)
  unfold t4OriginalPositive prob JSP960.BookSingleSurvival.PrefixMixture.mean
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [←mul_sum]
  congr 1
  have he (e : Edge) : bit (t4SeedHit {e} (A r))=if e∈(A r).toFinset then 1 else 0 := by
    unfold bit
    simp only [t4SeedHit_spec,Finset.singleton_subset_iff]
  change (∑ e ∈ physicalCompleteEdges n,bit (t4SeedHit {e} (A r)))=_
  simp only [he,←sum_filter, sum_const,nsmul_eq_mul,mul_one]
  rw [show (physicalCompleteEdges n).filter (fun e=>e∈(A r).toFinset)=(A r).toFinset by
    ext e; exact mem_filter.trans ⟨fun h=>h.2,fun h=>⟨hV r h,h⟩⟩]
  exact_mod_cast List.toFinset_card_of_nodup (hN r)

theorem t4_original_singleton_mean (n x y : ℕ) (hx : x<n) (hy : y<n) (hxy : x≠y) :
    (n.choose 2:ℝ)*t4OriginalPositive n {edge x y} =
      JSP960.BookSingleSurvival.PrefixMixture.mean (actualRankLaw (physicalCompleteOffers n))
        (fun r=>((actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r).length:ℝ)) := by
  rw [←t4_original_sum_singletons]
  have he (e : Edge) (h : e∈physicalCompleteEdges n) :
      t4OriginalPositive n {e}=t4OriginalPositive n {edge x y} := by
    rcases e with ⟨a,b⟩
    have hab := mem_physicalCompleteEdges.mp h
    rw [←edge_of_le hab.1.le]
    exact t4_singleton_mass_constant n _ _ _ _ (hab.1.trans hab.2) hab.2 hx hy hab.1.ne hxy
  rw [Finset.sum_congr rfl he]
  simp [nsmul_eq_mul,physicalCompleteEdges_card]
end
end JSP960.BookPrivateCavity.SameM
