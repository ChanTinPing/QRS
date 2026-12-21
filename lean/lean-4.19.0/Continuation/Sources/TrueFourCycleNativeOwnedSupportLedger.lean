module

public import TrueFourCycleNativeOwnedPhysicalParentClosure
public import TrueFourCycleNativeIndexedParentHullAdapter
public import TrueFourCycleNativeActualOwnedIndexedFrame
@[expose] public section

/-! A completed physically owned frame determines a card-one original
extra on the canonical old action tape. The old vertex hull has a
single possible support even when different declared core charts were
considered. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 7000000 in
theorem known_clean_preplant_has_one_closed_original_extra
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {T : Offer} {S : Finset ℕ} {full : List (Action C O)}
    (hCh : Chronology P (faceVerts T) full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (hTS : faceVerts T⊆S) (hKnown : S⊆advance P (faceVerts T) full)
    (hSize : (within S g.toFinset).card+2=2*S.card)
    (hClean : extraSnapshot P (within S g.toFinset) S full=∅) :
    let L := hCh.birthLog P hHost hCanon hSeed
    ∃ e, L.extra={e} ∧ e∈within S g.toFinset ∧ ActualVertexParentClosed L S := by
  classical
  intro L
  have hU : faceVerts T∪S=S := Finset.union_eq_right.mpr hTS
  have hDeclared : within S g.toFinset⊆within (faceVerts T∪S) g.toFinset := by rw [hU]
  have hClean' : extraSnapshot P (within S g.toFinset) (faceVerts T∪S) full=∅ := by rwa [hU]
  obtain ⟨hSub,hCnt⟩ := clean_preplant_reverse_exact_real_extra P hHost hCh hCanon hSeed
    hDeclared hKnown hClean'
  have hOld := hCh.extraSnapshot_eq P hHost hCanon hSeed
  rw [hU,faceEdges_card,faceVerts_card,hOld] at hCnt
  rw [hOld] at hSub
  change L.extra.card + 3 + 2 * S.card = (within S g.toFinset).card + 2 * 3 at hCnt
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (show L.extra.card=1 by omega)
  have hClose := known_clean_preplant_is_original_parent_closed P hHost hCh hCanon hSeed
    hDeclared hKnown hClean'
  exact ⟨e,he,hSub (he.symm ▸ Finset.mem_singleton_self _),hU ▸ hClose⟩

theorem known_tetra_extra_parent_hull
    {m : ℕ} (A : BirthLog m) (T : Offer) (x : ℕ) (e : Edge)
    (hI : A.initial=faceVerts T) (hSeed : A.seed=faceEdges T)
    (hEx : e∈A.extra) (hCore : e∈within (insert x (faceVerts T)) A.host)
    (hClosed : ActualVertexParentClosed A (insert x (faceVerts T))) :
    IsActualExtraParentHull A e (insert x (faceVerts T)) := by
  classical
  let S := insert x (faceVerts T)
  have hIn : A.initial⊆S := fun y hy=>Finset.mem_insert_of_mem (hI ▸ hy)
  obtain ⟨he,ha,hb⟩ := Finset.mem_filter.mp hCore
  have hc := A.hostCanonical e he
  have hExt : x∈edgeEnds e := by
    by_contra hNot
    have ha' : e.1∈faceVerts T := (Finset.mem_insert.mp ha).resolve_left
      (fun h=>hNot (h ▸ (Finset.mem_insert_self _ _ : e.1∈edgeEnds e)))
    have hb' : e.2∈faceVerts T := (Finset.mem_insert.mp hb).resolve_left
      (fun h=>hNot (h ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _) : e.2∈edgeEnds e)))
    have hSE : e∈A.seed := by
      have hEdge : edge e.1 e.2 = e := (edge_of_le hc.le).trans (Prod.eta e)
      rw [hSeed, ← hEdge]
      exact edge_mem_faceEdges_iff.mpr ⟨ha',hb',hc.ne⟩
    exact (Finset.mem_sdiff.mp hEx).2 (Finset.mem_union_left _ hSE)
  refine ⟨hIn,Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩,hClosed,?_⟩
  intro U hIU hEU _
  exact Finset.insert_subset_iff.mpr ⟨hEU hExt,hI ▸ hIU⟩

set_option maxHeartbeats 14000000 in
theorem known_closed_long_cone_extra_parent_hull
    {m L : ℕ} (A : BirthLog m) (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠xs i) (hL : 3≤L)
    (hI : A.initial={v,xs 0,xs (Fin.last L)})
    (hSeed : A.seed=conePathSeed v xs)
    (hInd : within (conePathVertices v xs) A.host=conePathCore v xs)
    (hKnown : conePathVertices v xs⊆A.enrolled)
    (hClosed : ActualVertexParentClosed A (conePathVertices v xs))
    {e : Edge} (hE : A.extra={e}) (hCore : e∈conePathCore v xs) :
    IsActualExtraParentHull A e (conePathVertices v xs) := by
  classical
  have hEx : e∈A.extra := hE.symm ▸ Finset.mem_singleton_self _
  obtain ⟨j,hj⟩ := parent_closed_cone_unique_extra_on_rim A v xs hv hL hI hSeed hInd hKnown hClosed hEx hCore
  have hSp := original_registered_spokes_of_parent_closed_cone A v xs hv hL hI hSeed hInd hKnown hClosed
  rw [hj]
  apply actual_parent_hull_of_indexed_link_cut A v xs j hv hI hKnown hClosed
  intro i hi
  have hRi : coneRim xs i∈conePathRims xs := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hC : coneRim xs i∈conePathCore v xs := Finset.mem_insert_of_mem (Finset.mem_union_right _ hRi)
  rw [←hInd] at hC
  obtain ⟨hHost,hA,hB⟩ := Finset.mem_filter.mp hC
  have hh : coneRim xs i∈within A.enrolled A.host :=
    Finset.mem_filter.mpr ⟨hHost,hKnown hA,hKnown hB⟩
  rw [←A.enrolled_partition] at hh
  have he : coneRim xs i∈A.ordinary :=
    (Finset.mem_union.mp hh).resolve_right (fun h=>
      hi (coneRim_injective xs ((Finset.mem_singleton.mp (hE ▸ h)).trans hj)))
  have hNot : coneRim xs i∉A.seed := by
    rw [hSeed]
    intro he'
    simp only [conePathSeed,Finset.mem_insert,Finset.mem_singleton] at he'
    rcases he' with eq|eq|eq
    · exact conePathClosure_not_rim xs (by omega) (eq ▸ hRi)
    · have hS : coneRim xs i∈conePathSpokes v xs :=
        Finset.mem_image.mpr ⟨0,Finset.mem_univ _,eq.symm⟩
      exact Finset.disjoint_left.mp (conePathSpokes_rims_disjoint v xs hv) hS hRi
    · have hS : coneRim xs i∈conePathSpokes v xs :=
        Finset.mem_image.mpr ⟨Fin.last L,Finset.mem_univ _,eq.symm⟩
      exact Finset.disjoint_left.mp (conePathSpokes_rims_disjoint v xs hv) hS hRi
  have hNe : xs i.castSucc≠xs i.succ := by
    intro eq
    have hi' := congrArg Fin.val (xs.injective eq)
    change i.val=i.val+1 at hi'
    omega
  exact ⟨(hv _).symm,(hv _).symm,hNe,hSp _,hSp _,he,hNot⟩

theorem known_actual_core_support_unique {m : ℕ} (A : BirthLog m)
    {S U : Finset ℕ} {e f : Edge} (hE : A.extra={e}) (hF : A.extra={f})
    (hS : IsActualExtraParentHull A e S) (hU : IsActualExtraParentHull A f U) :
    S=U := by
  have he : e=f := Finset.singleton_injective (hE.symm.trans hF)
  exact actual_extra_parent_hull_unique A e hS (he.symm ▸ hU)

end
end JSP960.TrueFourCycle
