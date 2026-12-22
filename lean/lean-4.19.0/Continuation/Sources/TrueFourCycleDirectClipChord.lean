module

public import TrueFourCycleDirectFirstAccepted
public import TrueFourCycleActualClipEnvelope
public import TrueFourCycleNonincidentClipDifference
public import TrueFourCycleNonincidentFixedTemplate
public import TrueFourCycleNonincidentOrdinaryRimCells
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival Set
open scoped BigOperators
noncomputable section

/-- All switchable internal faces are absent unless the original prefix
has a live chord. On the complement all mask rosters coincide, so the
difference of clipping defects is zero, irrespective of the common
all-off intrinsic dirty mass. -/
theorem live_mask_catalogue_eq_if_no_internal
    (full : List Offer) (roots : Finset ℕ) (on off : Offer→Bool)
    (hExt : ∀ T∈full,¬faceVerts T⊆roots → on T=off T)
    (hNone : ¬∃ T∈full,faceVerts T⊆roots) :
    full.filter on=full.filter off := by
  apply List.filter_congr
  intro T ht
  exact hExt T ht (fun h=>hNone ⟨T,ht,h⟩)

theorem clip_difference_only_when_chord_live
    (m z proxyM proxyZ base clean dirty nonM nonZ U : Fin 4→ℝ)
    (live : Fin 4→Bool) (liveFace : Prop) [Decidable liveFace] (p : ℝ)
    (hp : 0≤p) (hp₁ : p≤1)
    (hm : ∀ j,0≤m j ∧ m j≤1) (hz : ∀ j,0≤z j ∧ z j≤1)
    (hU : ∀ j,0≤U j) (hZero : ∀ j,live j=false→m j=0 ∧ z j=0)
    (hNoFace : ¬liveFace→m=z)
    (hIncident : ∀ j,m j≤proxyM j ∧ z j≤proxyZ j)
    (hProxy : ∀ j,proxyM j≤base j+nonM j ∧ proxyZ j≤base j+nonZ j)
    (hBase : ∀ j,base j≤clean j+dirty j ∧ clean j≤U j)
    (hNonneg : ∀ j,0≤dirty j ∧ 0≤nonM j ∧ 0≤nonZ j) :
    |fourRimClipDefect m U p-fourRimClipDefect z U p|≤
      if liveFace then p^(Finset.univ.filter fun j=>live j=false).card*
        (∑ j : Fin 4,if live j then 2*dirty j+nonM j+nonZ j else 0) else 0 := by
  classical
  by_cases hF : liveFace
  · rw [ite_eq_left hF]
    have mh : ∀ j,live j=true→|m j-min (m j) (U j)|≤dirty j+nonM j := by
      intro j _
      exact incident_last_actual_clip_cost _ _ _ _ _ _ _ (hIncident j).1
        (hProxy j).1 (hBase j).1 (hBase j).2 (hNonneg j).1 (hNonneg j).2.1
    have zh : ∀ j,live j=true→|z j-min (z j) (U j)|≤dirty j+nonZ j := by
      intro j _
      exact incident_last_actual_clip_cost _ _ _ _ _ _ _ (hIncident j).2
        (hProxy j).2 (hBase j).1 (hBase j).2 (hNonneg j).1 (hNonneg j).2.2
    have hM := live_rim_clipping_product m U live p (fun j=>dirty j+nonM j)
      hp hp₁ hm hU (fun j h=>(hZero j h).1) mh
    have hZ := live_rim_clipping_product z U live p (fun j=>dirty j+nonZ j)
      hp hp₁ hz hU (fun j h=>(hZero j h).2) zh
    dsimp only at hM hZ
    rw [nonincident_live_envelope_exact (fun j => dirty j + nonM j) live p] at hM
    rw [nonincident_live_envelope_exact (fun j => dirty j + nonZ j) live p] at hZ
    apply (abs_sub _ _).trans
    unfold fourRimClipDefect
    refine (add_le_add hM hZ).trans_eq ?_
    rw [←mul_add,←Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    cases h : live j <;> simp
    ring
  · rw [ite_eq_right hF,hNoFace hF,sub_self,abs_zero]

/-- Exact internal seed, suitable for the actual stopped first-extra
theorem. Every eligible inserted triangle is part of this seed. Its
non-rim chord is not paid as a first extra, but as an additional
observed positive edge of the original prefix. -/
theorem direct_exact_seed_includes_live_chord
    (g : Graph) (roots : Finset ℕ) (rim : Finset Edge) (Z : Offer)
    (hFace : Eligible g Z) (hIn : faceVerts Z⊆roots)
    (hRim : ∀ e∈rim,e.1∈roots ∧ e.2∈roots)
    (hChord : ∃ c∈faceEdges Z,c∉rim) :
    let seed := within roots g.toFinset
    let live := rim∩g.toFinset
    live.card+1≤seed.card ∧ 3≤seed.card := by
  classical
  intro seed live
  have hS : live⊆seed := by
    intro e he
    obtain ⟨hR,hG⟩ := Finset.mem_inter.mp he
    exact Finset.mem_filter.mpr ⟨hG,hRim e hR⟩
  have hZ := native_pivot_faceEdges_within g Z roots hFace hIn
  obtain ⟨c,hC,hNot⟩ := hChord
  have hOut : c∉live := fun he=>hNot (Finset.mem_inter.mp he).1
  have hI : insert c live⊆seed := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hZ hC
    · exact hS he
  have h := Finset.card_le_card hI
  rw [Finset.card_insert_of_notMem hOut] at h
  exact ⟨h,by simpa [faceEdges_card] using Finset.card_le_card hZ⟩

end
end JSP960.TrueFourCycle
