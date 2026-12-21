module

public import TrueFourCycleNativeConeReverseLabels
public import TrueFourCycleNativeOpenFirstRole
@[expose] public section

/-! From a geometrically selected clean cone to its actual named roster.
Only the literal completeness of the T-disabled offer catalogue is used. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem cone_seed_recovers_face_vertices
    {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ) (hL : 3≤L) (hV : ∀ i,v≠xs i)
    (T : Offer) (hT : faceEdges T=conePathSeed v xs) :
    faceVerts T={v,xs 0,xs (Fin.last L)} := by
  have hA : edge v (xs 0)∈faceEdges T := by rw [hT]; simp [conePathSeed]
  have hB : edge v (xs (Fin.last L))∈faceEdges T := by rw [hT]; simp [conePathSeed]
  obtain ⟨hV₁,hX₁,_⟩ := edge_mem_faceEdges_iff.mp hA
  obtain ⟨_,hX₂,_⟩ := edge_mem_faceEdges_iff.mp hB
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  · have hX : xs 0≠xs (Fin.last L) := fun he=>by
      have h := congrArg Fin.val (xs.injective he)
      change 0=L at h
      omega
    rw [faceVerts_card]
    simp [hV,hX]

set_option maxHeartbeats 10000000 in
theorem actual_open_core_named_roster_from_disabled_completeness
    {L : ℕ} {g : Graph} (os : List Offer) (T : Offer) (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (hL : 3≤L) (hV : ∀ i,v≠xs i) (hSeed : faceEdges T=conePathSeed v xs)
    (hCore : within (conePathVertices v xs) g.toFinset=conePathCore v xs)
    (hEnabled : ∀ U∈os,enabled (faceEdges T) U=true)
    (hComplete : ∀ U : Offer,faceEdges U⊆g.toFinset→U≠T→U∈os)
    (ban : Finset Offer) (hBan : ∀ U∈os,U∈ban↔faceEdges U⊆conePathCore v xs) :
    ∃ τ : Fin L→OfferType os,
      (∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ}) ∧
      (∀ U∈os,U∈ban↔∃ j,(τ j).val=U) := by
  classical
  obtain ⟨a,hA⟩ := named_abstract_faces_from_indexed_cone v xs hV
  have hInside (j : Fin L) : faceEdges (a j)⊆conePathCore v xs :=
    named_face_sub_cone_core v xs hV (a j) j (hA j)
  have hNo (j : Fin L) : a j≠T := by
    intro h
    have he : coneRim xs j∈faceEdges T := by
      rw [←h,coneFace_exact_edges v xs hV (a j) j (hA j)]
      simp
    rw [hSeed,conePathSeed,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at he
    have hR : coneRim xs j∈conePathRims xs := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    rcases he with h|h|h
    · exact conePathClosure_not_rim xs (by omega) (h ▸ hR)
    · exact coneSpoke_ne_coneRim v xs hV 0 j h.symm
    · exact coneSpoke_ne_coneRim v xs hV (Fin.last L) j h.symm
  have hMem (j : Fin L) : a j∈os := by
    apply hComplete (a j) _ (hNo j)
    intro e he
    exact (Finset.mem_filter.mp (hCore.symm ▸ hInside j he)).1
  let τ (j : Fin L) : OfferType os := ⟨a j,List.mem_toFinset.mpr (hMem j)⟩
  refine ⟨τ,hA,?_⟩
  intro U hU
  rw [hBan U hU]
  constructor
  · intro h
    obtain ⟨j,hJ⟩ := only_declared_path_faces_are_enabled v xs hV hL U (faceEdges T)
      (hSeed.symm ▸ Finset.Subset.refl _) h (hEnabled U hU)
    exact ⟨j,offer_eq_of_verts_eq ((hA j).trans hJ.symm)⟩
  · rintro ⟨j,rfl⟩
    exact hInside j

end
end JSP960.TrueFourCycle
