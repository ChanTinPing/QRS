module

public import TrueFourCycleNativePreplantedAttachment
public import TrueFourCycleBirthColour
@[expose] public section

/-! Off-core invocation types in a clean record use their literal
first-birth pivot. Both sibling host edges are determined by the
physical proposed offer, even if this invocation is in a later
replica and the label was enrolled previously. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 2000000 in
theorem clean_noncore_invocation_has_original_birth_pivot
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hClean : extraSnapshot P seed seen xs=∅)
    (c : C) (o : O) (ho : Action.invoke c o∈xs) (hOff : ¬faceEdges (P.kind o)⊆seed) :
    let hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
    let L := h.birthLog P hHost hCanon hSeed
    let v := visit P c o
    ∃ i, v.third=L.label i ∧ ({v.pivot false,v.pivot true} : Finset ℕ)={L.parent i false,L.parent i true} := by
  classical
  intro hSeed L v
  have hEx : L.extra=∅ := (h.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hClean
  have hMark : L.repairMarks offers=∅ := by
    apply Finset.card_eq_zero.mp
    have hS (U : Finset ℕ) : (within U L.seed).card≤L.seed.card*U.card := by
      by_cases he : U=∅
      · simp [he,within]
      · exact (Finset.card_filter_le _ _).trans
          (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)))
    have hBound := L.repairMarks_card offers L.seed.card hS
    rwa [hEx,Finset.card_empty,mul_zero,Nat.le_zero] at hBound
  have hK : L.asResourceForest.retain (L.repairMarks offers)=∅ := by simp [ResourceForest.retain,hMark]
  have hKinds := preplanted_enabled_or_inside P seed seen hHost hAll
  have hOri := preplanted_outside_orientation P hHost h hc hCanon hSeed hKinds hRoots offers hOffer
  have hEn := h.birthLog_enrolled P hHost hCanon hSeed
  obtain ⟨hCat,hVerts⟩ := h.invoked_face_known P ho
  have hTy := (P.sound c o hCat).1
  have hAd : L.asEnrollment.admitted (P.kind o) :=
    ⟨L.known_face_registered _ (hHost _ hTy) (hEn.symm ▸ hVerts),(hKinds _ hTy).resolve_right hOff⟩
  have hRead : Action.read c o∈xs := by
    obtain ⟨pre,post,he⟩ := List.append_of_mem ho
    exact he.symm ▸ List.mem_append_left _ ((he ▸ hc).invoke_has_read)
  have hNat : NativeFocus P L offers c := by
    intro e he
    have hOrd : e∈L.ordinary := by
      have hu := actual_registered_focus_at_read P h hHost hCanon seed hSeed hRead he
      change e∈L.ordinary∪L.extra at hu
      simpa only [hEx,Finset.union_empty] using hu
    refine ⟨hOrd,by rw [hMark]; simp,fun hn=>?_⟩
    exact hOri.2 c o ho e he hOrd hn (by change e∉L.asResourceForest.retain (L.repairMarks offers); rw [hK]; simp)
  obtain ⟨i,hi,hP,hChild⟩ := native_unmarked_children P L offers hCat (hOffer _ hTy) hAd hNat
  have hV := visit_spec P hCat
  have hCanonV := hCanon _ (List.mem_toFinset.mpr (P.focusInHost c _ hV.2))
  change v.pivot false<v.pivot true at hCanonV
  have hVFace : v.face=P.kind o := hV.1
  have hVFocus : edge (v.pivot false) (v.pivot true) ∈ (P.data c).focus := by
    rw [edge_of_le hCanonV.le]
    exact hV.2
  have hE : edge (v.pivot false) (v.pivot true) ∈ faceEdges (P.kind o) := by
    rw [←hVFace]
    rw [faceEdges_eq_of_three v.left_mem v.right_mem v.third_mem v.pivot_ne
      (v.third_ne false).symm (v.third_ne true).symm]
    simp
  rw [L.birthFace_edges i hi] at hE
  have hGood : edge (v.pivot false) (v.pivot true) = edge (L.parent i false) (L.parent i true) := by
    rcases Finset.mem_insert.mp hE with hE|hE
    · exact hE
    · obtain hEq|hEq := Finset.mem_insert.mp hE
      · have hb : L.bornEdge i false∈(P.data (P.next o)).focus := by rw [hChild]; simp
        rw [P.childFocus c o hCat] at hb
        exact ((Finset.mem_sdiff.mp hb).2 (hEq ▸ hVFocus)).elim
      · have hb : L.bornEdge i true∈(P.data (P.next o)).focus := by rw [hChild]; simp
        rw [P.childFocus c o hCat] at hb
        exact ((Finset.mem_sdiff.mp hb).2 ((Finset.mem_singleton.mp hEq) ▸ hVFocus)).elim
  have hPivot : ({v.pivot false,v.pivot true} : Finset ℕ) = {L.parent i false,L.parent i true} := by
    simpa only [edgeEnds_edge] using congrArg edgeEnds hGood
  have hVerts : ({v.third,v.pivot false,v.pivot true} : Finset ℕ) = L.birthVertices i :=
    v.verts.symm.trans (hVFace ▸ hi)
  change insert v.third ({v.pivot false,v.pivot true} : Finset ℕ)=
    insert (L.label i) ({L.parent i false,L.parent i true} : Finset ℕ) at hVerts
  rw [hPivot] at hVerts
  have hv : v.third∈insert (L.label i) ({L.parent i false,L.parent i true} : Finset ℕ) :=
    hVerts ▸ Finset.mem_insert_self _ _
  have hLabel : v.third=L.label i := by
    refine (Finset.mem_insert.mp hv).resolve_right (fun hn=>?_ )
    rw [←hPivot] at hn
    rcases Finset.mem_insert.mp hn with h₁|h₁
    · exact v.third_ne false h₁
    · exact v.third_ne true (Finset.mem_singleton.mp h₁)
  exact ⟨i,hLabel,hPivot⟩

end
end JSP960.TrueFourCycle

