module

public import TrueFourCycleNativeParentHullDefs
public import TrueFourCycleNativeConeDirectedGate
public import TrueFourCycleNativeActualOpenReplay
public import BookSingleSurvivalAllPairPool
@[expose] public section

/-! Reverse geometry: the spokes of any fully enrolled, parent-closed
actual induced long cone are ordinary in the original three-seed
birth log. In particular a unique physical extra in such a cone
lies on one of the nonseed consecutive rim edges.

Recovery draft: strict replay pending on the restored dependency graph. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.AllPairPool
noncomputable section

set_option maxHeartbeats 18500000 in
theorem original_registered_spokes_of_parent_closed_cone
    {m L : ℕ} (A : BirthLog m) (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠xs i) (hL : 3≤L)
    (hI : A.initial={v,xs 0,xs (Fin.last L)})
    (hSeed : A.seed=conePathSeed v xs)
    (hInd : within (conePathVertices v xs) A.host=conePathCore v xs)
    (hKnown : conePathVertices v xs⊆A.enrolled)
    (hClosed : ActualVertexParentClosed A (conePathVertices v xs)) :
    ∀ j,coneSpoke v xs j∈A.ordinary := by
  classical
  intro j
  let z := xs j
  have hZ : z∈conePathVertices v xs :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  change edge v z∈A.ordinary
  by_cases hzI : z∈A.initial
  · rw [hI] at hzI
    simp only [Finset.mem_insert,Finset.mem_singleton] at hzI
    rcases hzI with eq|eq|eq
    · exact (hv j eq.symm).elim
    · rw [eq]
      apply Finset.mem_union_left
      rw [hSeed]
      simp [conePathSeed]
    · rw [eq]
      apply Finset.mem_union_left
      rw [hSeed]
      simp [conePathSeed]
  · obtain ⟨i,hi⟩ := enrolled_nonseed_born A (hKnown hZ) hzI
    let y₀:=A.parent i false
    let y₁:=A.parent i true
    have hY₀ : y₀∈conePathVertices v xs := by
      apply hClosed z hZ
      rw [←hi,A.backSlots_at_birth]
      exact Finset.mem_insert_self _ _
    have hY₁ : y₁∈conePathVertices v xs := by
      apply hClosed z hZ
      rw [←hi,A.backSlots_at_birth]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hY : y₀≠y₁ := fun e=>Bool.false_ne_true (A.twoParents i e)
    have hz₀ : z≠y₀ := by
      intro h
      have hLt := A.older i false
      change A.rank y₀<A.rank (A.label i) at hLt
      rw [hi,←h] at hLt
      exact (lt_irrefl _ hLt)
    have hz₁ : z≠y₁ := by
      intro h
      have hLt := A.older i true
      change A.rank y₁<A.rank (A.label i) at hLt
      rw [hi,←h] at hLt
      exact (lt_irrefl _ hLt)
    obtain ⟨U,hU⟩ := offer_exists_on_three y₀ y₁ z hY hz₀ hz₁
    have hO₀ : edge z y₀∈A.ordinary := hi ▸ A.bornEdge_ordinary i false
    have hO₁ : edge z y₁∈A.ordinary := hi ▸ A.bornEdge_ordinary i true
    have host (e : Edge) (ho : e∈A.ordinary) : e∈A.host :=
      (Finset.mem_filter.mp (A.ordinaryWithin ho)).1
    have hE₀ := enrolled_pair_in_within (A.pivotInHost i) hY₀ hY₁
    have hE₁ := enrolled_pair_in_within ((edge_comm z y₀) ▸ host _ hO₀) hY₀ hZ
    have hE₂ := enrolled_pair_in_within ((edge_comm z y₁) ▸ host _ hO₁) hY₁ hZ
    have hFace : faceEdges U⊆conePathCore v xs := by
      rw [←hInd,faceEdges_eq_of_three
        (show y₀∈faceVerts U by rw [hU]; simp)
        (show y₁∈faceVerts U by rw [hU]; simp)
        (show z∈faceVerts U by rw [hU]; simp) hY hz₀.symm hz₁.symm]
      intro e he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl <;> assumption
    have hAnchor := every_preplanted_long_path_face_meets_anchor v xs hv hL U hFace
    rw [hU] at hAnchor
    simp only [Finset.mem_insert,Finset.mem_singleton] at hAnchor
    rcases hAnchor with eq|eq|eq
    · exact eq.symm ▸ ((edge_comm z y₀) ▸ hO₀)
    · exact eq.symm ▸ ((edge_comm z y₁) ▸ hO₁)
    · exact (hv j eq).elim

set_option maxHeartbeats 10000000 in
theorem parent_closed_cone_unique_extra_on_rim
    {m L : ℕ} (A : BirthLog m) (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠xs i) (hL : 3≤L)
    (hI : A.initial={v,xs 0,xs (Fin.last L)})
    (hSeed : A.seed=conePathSeed v xs)
    (hInd : within (conePathVertices v xs) A.host=conePathCore v xs)
    (hKnown : conePathVertices v xs⊆A.enrolled)
    (hClosed : ActualVertexParentClosed A (conePathVertices v xs))
    {e : Edge} (hE : e∈A.extra) (hCore : e∈conePathCore v xs) :
    ∃ j : Fin L,e=coneRim xs j := by
  classical
  have hSpokes := original_registered_spokes_of_parent_closed_cone A v xs hv hL hI hSeed hInd hKnown hClosed
  rcases Finset.mem_insert.mp hCore with eq|hCore
  · have hS : e∈A.seed := by rw [eq,hSeed]; exact Finset.mem_insert_self _ _
    exact ((Finset.mem_sdiff.mp hE).2 (Finset.mem_union_left _ hS)).elim
  · rcases Finset.mem_union.mp hCore with hSp|hRi
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hSp
      exact ((Finset.mem_sdiff.mp hE).2 (hj ▸ hSpokes j)).elim
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hRi
      exact ⟨j,hj.symm⟩

end
end JSP960.TrueFourCycle

