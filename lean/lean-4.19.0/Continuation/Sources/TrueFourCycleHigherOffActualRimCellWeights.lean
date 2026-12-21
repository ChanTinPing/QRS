module

public import TrueFourCycleHigherOffInducedCellCode
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival
open JSP960.CodegreeMomentAssembly Finset
open scoped BigOperators Classical
noncomputable section

def higherOffCellLive {n : ℕ} (v : HigherOffTuple n) (seed : Finset Edge) :
    Finset (Fin 4) :=
  Finset.univ.filter (fun i=>nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2 i∈seed)

theorem higher_off_cell_live_count {n : ℕ} (v : HigherOffTuple n)
    (seed : Finset Edge) (hRim : Function.Injective
      (nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2)) (S : Finset (Fin 4))
    (hLive : S⊆higherOffCellLive v seed) :
    4≤seed.card+(Sᶜ\higherOffCellLive v seed).card := by
  let V := higherOffCellLive v seed
  have hV : V.card≤seed.card := by
    let e : Fin 4↪Edge := ⟨_,hRim⟩
    have hCard : (V.map e).card=V.card := by simp
    rw [←hCard]
    apply Finset.card_le_card
    intro f hf
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hf
    exact (Finset.mem_filter.mp hi).2
  have hEq : Sᶜ\V=Vᶜ := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_compl]
    exact ⟨And.right,fun h=>⟨fun hi=>h (hLive hi),h⟩⟩
  rw [hEq,Finset.card_compl,Fintype.card_fin]
  omega

theorem higher_off_masked_rim_absent_from_induced_cell {n : ℕ}
    (T : Finset Offer) (g : Graph) (v : HigherOffTuple n)
    (seed : Finset Edge) (hs : seed=within (higherOffSeen v) g.toFinset)
    (i : Fin 4) (hi : i∉higherOffCellLive v seed) :
    ∀ w, nativeRimOffReadout T g v.1 v.2.1 v.2.2.1 v.2.2.2 w i=0 := by
  intro w
  unfold nativeRimOffReadout
  have hNo : nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2 i ∉
      nativeRimOffGraph T g v.1 v.2.1 v.2.2.1 v.2.2.2 w := by
    intro h
    have hG := mem_of_mem_scan _ _ h
    apply hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [hs]
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr hG,?_⟩
    have hEnds (x y : ℕ) (hx : x∈higherOffSeen v) (hy : y∈higherOffSeen v) :
        (edge x y).1∈higherOffSeen v ∧ (edge x y).2∈higherOffSeen v := by
      rcases le_total x y with h|h
      · rw [edge_of_le h]; exact ⟨hx,hy⟩
      · rw [edge_comm,edge_of_le h]; exact ⟨hy,hx⟩
    fin_cases i <;> apply hEnds <;> simp [higherOffSeen]
  simp [hNo,bit]

theorem higher_off_missing_active_actual_cell_zero {n : ℕ}
    (T : Finset Offer) (g : Graph) (v : HigherOffTuple n)
    (seed : Finset Edge) (hs : seed=within (higherOffSeen v) g.toFinset)
    (active : Finset (Fin 4)) (hMissing : ¬active⊆higherOffCellLive v seed) (q_H : ℝ) :
    suffixPartitionContribution (suffixLaw T g)
      (nativeRimOffReadout T g v.1 v.2.1 v.2.2.1 v.2.2.2) q_H active=0 := by
  unfold suffixPartitionContribution
  rw [higher_off_zero_if_any_active_absent (suffixLaw T g) _ active (higherOffCellLive v seed)
    (higher_off_masked_rim_absent_from_induced_cell T g v seed hs) hMissing,zero_mul]

#print axioms higher_off_cell_live_count
#print axioms higher_off_missing_active_actual_cell_zero
end
end JSP960.TrueFourCycle
