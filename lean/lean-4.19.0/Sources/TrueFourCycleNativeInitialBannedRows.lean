module

public import TrueFourCycleNativeInitialNumericBound
@[expose] public section

/-! The genuine live-row calibration survives declaring the
entire link, not just a bounded list of named faces. On an
individual resource the open chain removes at most two faces;
suppressing the anchored triangle adds at most one removal. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {L : ℕ}

theorem actual_open_link_banned_rows_remove_at_most_three
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→Offer) (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    (T : Offer) (os : List Offer) (ban : Finset Offer)
    (hBan : ∀ A∈os,A∈ban → A=T ∨ ∃ j,τ j=A)
    (e : Edge) :
    (incidence (os.toFinset \ (trimOffers os ban).toFinset) e).card≤3 := by
  classical
  let core := Finset.univ.image τ
  let seed := conePathCore v vs
  have hRows : (incidence core e).card≤2 := by
    have hG (A : Offer) (hA : A∈core) : faceEdges A⊆seed := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
      rw [coneFace_exact_edges v vs hv (τ j) j (hτ j)]
      intro e he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨j.castSucc,Finset.mem_univ _,rfl⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨j.succ,Finset.mem_univ _,rfl⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    have heq : namedOldCoreTypes seed core=core := by
      ext A
      simp only [namedOldCoreTypes,Finset.mem_filter]
      exact ⟨And.left,fun h=>⟨h,hG A h⟩⟩
    have h := open_cone_named_rows_card_le_two v vs hv τ hτ seed core
      (fun _ h _=>by simpa [core] using h) e
    rwa [heq] at h
  have hInc : incidence (os.toFinset \ (trimOffers os ban).toFinset) e⊆
      (incidence core e)∪{T} := by
    intro A hA
    obtain ⟨hR,hE⟩ := Finset.mem_filter.mp hA
    obtain ⟨hOld,hNew⟩ := Finset.mem_sdiff.mp hR
    have hOld' := List.mem_toFinset.mp hOld
    have hB : A∈ban := by
      by_contra hn
      exact hNew (List.mem_toFinset.mpr ((mem_trim_iff os ban A).mpr ⟨hOld',hn⟩))
    rcases hBan A hOld' hB with rfl|⟨j,hj⟩
    · simp
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨
        Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩,hE⟩)
  exact (Finset.card_le_card hInc).trans ((Finset.card_union_le _ _).trans (by simp; omega))

end
end JSP960.TrueFourCycle

