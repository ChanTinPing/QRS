module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleNativeOwnedSupportLedger
public import TrueFourCycleOpenWedgeOwnerOrientation
@[expose] public section

/-! The length-two case uses the known geometric four-vertex hull
lemma. This use asserts nothing about the two unavailable faces. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 12000000 in
theorem known_closed_open_wedge_parent_hull
    {m L : ℕ} (A : BirthLog m) {T : Offer} (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠xs i) (hL : 2≤L) (hInit : A.initial=faceVerts T)
    (hT : faceVerts T={v,xs 0,xs (Fin.last L)})
    (hSeed : A.seed=faceEdges T) (hForm : faceEdges T=conePathSeed v xs)
    (hInd : within (conePathVertices v xs) A.host=conePathCore v xs)
    (hKnown : conePathVertices v xs⊆A.enrolled)
    (hClosed : ActualVertexParentClosed A (conePathVertices v xs))
    {e : Edge} (hExtra : A.extra={e}) (hCore : e∈within (conePathVertices v xs) A.host) :
    IsActualExtraParentHull A e (conePathVertices v xs) := by
  classical
  by_cases hLen : 3≤L
  · exact known_closed_long_cone_extra_parent_hull A v xs hv hLen (hInit.trans hT)
      (hSeed.trans hForm) hInd hKnown hClosed hExtra (hInd ▸ hCore)
  · have hl : L=2 := by omega
    subst L
    have hU : (Finset.univ : Finset (Fin 3))={0,1,2} := by decide
    have hS : conePathVertices v xs=insert (xs 1) (faceVerts T) := by
      simp [conePathVertices,hU,hT,show (Fin.last 2 : Fin 3)=2 from rfl,
        Finset.image_insert,Finset.image_singleton,Finset.insert_comm]
    rw [hS] at hClosed hCore ⊢
    exact known_tetra_extra_parent_hull A T (xs 1) e hInit hSeed
      (hExtra.symm ▸ Finset.mem_singleton_self _) hCore hClosed

structure OpenWedgeChartCore where
  len : ℕ
  path : Fin (len+1)↪ℕ

def OpenWedgeChartCore.support (v : ℕ) (F : OpenWedgeChartCore) : Finset ℕ :=
  conePathVertices v F.path

def OpenWedgeChartCore.valid (T : Offer) (g : Graph) (v : ℕ) (first fake : Edge)
    (F : OpenWedgeChartCore) : Prop :=
  2≤F.len ∧ (∀ i,v≠F.path i) ∧
    faceVerts T={v,F.path 0,F.path (Fin.last F.len)} ∧ faceEdges T=conePathSeed v F.path ∧
    within (F.support v) g.toFinset=conePathCore v F.path ∧
    first=coneSpoke v F.path 0 ∧ fake=conePathClosure F.path

theorem OpenWedgeChartCore.support_injective_on_valid
    {T : Offer} {g : Graph} {v : ℕ} {first fake : Edge} {F J : OpenWedgeChartCore}
    (hF : F.valid T g v first fake) (hJ : J.valid T g v first fake)
    (hS : F.support v=J.support v) : F=J := by
  rcases F with ⟨L,xs⟩
  rcases J with ⟨M,ys⟩
  obtain ⟨hL,hV,_,_,hc,hf,he⟩ := hF
  obtain ⟨_,hW,_,_,hC,hF,hE⟩ := hJ
  have hCore := hc.symm.trans ((congrArg (fun s=>within s g.toFinset) hS).trans hC)
  obtain ⟨rfl,hp⟩ := open_wedge_owner_orientation_unique v xs ys hL hV hW hS hCore
    (hE.symm.trans he) (hf.symm.trans hF)
  rw [eq_of_heq hp]

def OpenWedgeChartCore.owns (T : Offer) (v : ℕ) (first fake : Edge)
    (P : Presentation O C g os) (full : List (Action C O)) (F : OpenWedgeChartCore) : Prop :=
  F.valid T g v first fake ∧ F.support v⊆advance P (faceVerts T) full ∧
    extraSnapshot P (within (F.support v) g.toFinset) (F.support v) full=∅

theorem open_wedge_owner_hull
    {T : Offer} {v : ℕ} {first fake : Edge} {F : OpenWedgeChartCore}
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {full : List (Action C O)} (hCh : Chronology P (faceVerts T) full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (hOwn : OpenWedgeChartCore.owns T v first fake P full F) :
    let A := hCh.birthLog P hHost hCanon hSeed
    ∃ e,A.extra={e} ∧ IsActualExtraParentHull A e (F.support v) := by
  classical
  intro A
  obtain ⟨⟨hL,hV,hT,hForm,hInd,_,_⟩,hKnown,hClean⟩ := hOwn
  have hTS : faceVerts T⊆F.support v := by
    rw [hT]
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨Fin.last F.len,Finset.mem_univ _,rfl⟩)
  have hSize : (within (F.support v) g.toFinset).card+2=2*(F.support v).card := by
    rw [hInd,OpenWedgeChartCore.support,conePathCore_card v F.path hV hL,
      conePathVertices_card v F.path hV]
    omega
  obtain ⟨e,he,hC,hPar⟩ := known_clean_preplant_has_one_closed_original_extra P hHost
    hCh hCanon hSeed hTS hKnown hSize hClean
  have hEnroll : F.support v⊆A.enrolled := by
    rw [hCh.birthLog_enrolled P hHost hCanon hSeed]
    exact hKnown
  exact ⟨e,he,known_closed_open_wedge_parent_hull A v F.path hV hL rfl hT rfl hForm
    hInd hEnroll hPar he hC⟩

theorem open_wedge_owner_unique
    {T : Offer} {v : ℕ} {first fake : Edge} {F J : OpenWedgeChartCore}
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {full : List (Action C O)} (hCh : Chronology P (faceVerts T) full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (hF : OpenWedgeChartCore.owns T v first fake P full F)
    (hJ : OpenWedgeChartCore.owns T v first fake P full J) : F=J := by
  obtain ⟨e,he,hE⟩ := open_wedge_owner_hull P hHost hCh hCanon hSeed hF
  obtain ⟨f,hf,hF'⟩ := open_wedge_owner_hull P hHost hCh hCanon hSeed hJ
  exact OpenWedgeChartCore.support_injective_on_valid hF.1 hJ.1
    (known_actual_core_support_unique _ he hf hE hF')

end
end JSP960.TrueFourCycle
