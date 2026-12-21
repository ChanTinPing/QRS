module

public import TrueFourCycleNativeLateScaffoldRowsProjection
public import TrueFourCycleNativeLateExactRejectedChartMarks
public import TrueFourCycleNativeEnlargedBanIncidences
@[expose] public section

/-! Uniform per-resource budget for the declared tetrahedron
and its enlarged old preplant. Its source is the actual retained
birth forest, not the total length or number of old charged rows. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {m : ℕ}

theorem old_declared_tetra_trim_removes_at_most_78_per_row
    (L : BirthLog m) (M : Finset Edge) (hClean : L.extra=∅)
    (hSix : L.seed.card=6) (hM : M.card≤20)
    (birthType : Fin m→Offer) (hType : ∀ i,faceVerts (birthType i)=L.birthVertices i)
    (os : List Offer) (ban : Finset Offer)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆preplantRetainedPairs L (L.retainedBirths M))
    (e : Edge) :
    (incidence (os.toFinset\(trimOffers os ban).toFinset) e).card≤78 := by
  have h := enlarged_clean_old_trim_incidence_budget L M hClean birthType hType os ban hBan e
  rw [hSix] at h
  omega

theorem declared_tetra_initial_trim_removes_at_most_36_per_row
    (seed : Finset Edge) (hSix : seed.card=6) (os : List Offer) (ban : Finset Offer)
    (hBan : ∀ T∈os,T∈ban→faceEdges T⊆seed) (e : Edge) :
    (incidence (os.toFinset\(trimOffers os ban).toFinset) e).card≤36 := by
  classical
  have hSub : incidence (os.toFinset\(trimOffers os ban).toFinset) e⊆
      incidence (disabledList seed os.toFinset) e := by
    intro T hT
    obtain ⟨hh,he⟩ := Finset.mem_filter.mp hT
    obtain ⟨ho,hGone⟩ := Finset.mem_sdiff.mp hh
    have hO := List.mem_toFinset.mp ho
    have hB : T∈ban := by
      by_contra hNo
      exact hGone (List.mem_toFinset.mpr ((mem_trim_iff os ban T).mpr ⟨hO,hNo⟩))
    have hCore := hBan T hO hB
    have hOff : enabled seed T=false := by
      simp only [enabled,Finset.inter_eq_left.mpr hCore,faceEdges_card]
      decide
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ho,hOff⟩,he⟩
  refine (Finset.card_le_card hSub).trans ?_
  simpa [hSix] using disabled_incidence_le seed os.toFinset e

end
end JSP960.TrueFourCycle
