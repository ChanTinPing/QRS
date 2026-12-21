module

public import TrueFourCycleNativeActualIndexedReplay
public import TrueFourCycleNativeCoveredFullLink
@[expose] public section

/-! For a declared open cone whose named gates occur as actual
invocations, clean completion on that preplant reconstructs its
original one-extra history. No assumption about the original
physical extra set is made in the reverse direction. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 15000000 in
theorem actual_open_named_invokes_enroll_declared_vertices
    (P : Presentation O C g os)
    {seen : Finset ℕ} {full : List (Action C O)}
    (h : Chronology P seen full) {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (hL : 0<L) (τ : Fin L→Offer) (hτ : ∀ j,faceVerts (τ j)={v,xs j.castSucc,xs j.succ})
    (hInv : ∀ j,∃ c o,Action.invoke c o∈full ∧ P.kind o=τ j) :
    conePathVertices v xs⊆advance P seen full := by
  classical
  have hF (j : Fin L) : faceVerts (τ j)⊆advance P seen full := by
    obtain ⟨c,o,ho,he⟩ := hInv j
    exact he ▸ (h.invoked_face_known P ho).2
  intro u hu
  unfold conePathVertices at hu
  rcases Finset.mem_insert.mp hu with rfl|hu
  · exact hF ⟨0,hL⟩ (by rw [hτ]; simp)
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    by_cases hj : j.val<L
    · let i : Fin L := ⟨j.val,hj⟩
      have hI : i.castSucc=j := Fin.ext rfl
      rw [←hI]
      exact hF i (by rw [hτ]; simp)
    · let i : Fin L := ⟨L-1,by omega⟩
      have hI : i.succ=j := by
        apply Fin.ext
        have hj' := j.isLt
        change L-1+1=j.val
        omega
      rw [←hI]
      exact hF i (by rw [hτ]; simp)

set_option maxHeartbeats 17000000 in
theorem covered_clean_open_cone_has_exactly_one_true_extra
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {T : Offer} {full : List (Action C O)}
    (h : Chronology P (faceVerts T) full) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i) (hL : 3≤L)
    (hT : faceVerts T={v,xs 0,xs (Fin.last L)})
    (hInd : within (conePathVertices v xs) g.toFinset=conePathCore v xs)
    (τ : Fin L→Offer) (hτ : ∀ j,faceVerts (τ j)={v,xs j.castSucc,xs j.succ})
    (hInv : ∀ j,∃ c o,Action.invoke c o∈full ∧ P.kind o=τ j)
    (hClean : extraSnapshot P (conePathCore v xs) (conePathVertices v xs) full=∅) :
    (extraSnapshot P (faceEdges T) (faceVerts T) full).card=1 ∧
      extraSnapshot P (faceEdges T) (faceVerts T) full⊆conePathCore v xs := by
  classical
  let S := conePathVertices v xs
  have hSeen : faceVerts T⊆S := by
    rw [hT]
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨Fin.last L,Finset.mem_univ _,rfl⟩)
  have hUnion : faceVerts T∪S=S := Finset.union_eq_right.mpr hSeen
  have hN := actual_open_named_invokes_enroll_declared_vertices P h v xs (by omega) τ hτ hInv
  have hH : conePathCore v xs⊆within (faceVerts T∪S) g.toFinset := by rw [hUnion,hInd]
  obtain ⟨hSub,hCard⟩ := clean_preplant_reverse_exact_real_extra P hHost h hCanon hSeed hH hN
    (show extraSnapshot P (conePathCore v xs) (faceVerts T∪S) full=∅ by rwa [hUnion])
  have hVC : S.card=L+2 := by
    unfold S conePathVertices
    rw [Finset.card_insert_of_not_mem,Finset.card_image_of_injective _ xs.injective,Finset.card_univ,Fintype.card_fin]
    · intro hM
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hM
      exact hV i hi.symm
  refine ⟨?_,hSub⟩
  rw [hUnion,hVC,faceEdges_card,faceVerts_card,conePathCore_card v xs hV (by omega)] at hCard
  omega

end
end JSP960.TrueFourCycle

