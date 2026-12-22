module

public import TrueFourCycleNativeActualPairedSideCalibration
public import TrueFourCycleNativeCleanCoreChronological
@[expose] public section

/-! Every retained ordinary invocation obtained from a singleton
actual root has the physical two-spoke shape. This survives the
private re-root, with the invoked offer as the exact local parent. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem CatalogReadAncestry.invoked_catalog_with_admissible_port
    (hinit : ∀ T∈os,Eligible g T)
    {r d : Call Root g os B} {p : Address Root g os B}
    {ws : CatalogTape Root g os B}
    (h : CatalogReadAncestry (actualPresentation Root g os B hinit) r d p ws)
    (hStart : ActualCorePort os.toFinset r) :
    ∀ (c : Call Root g os B) (o : Address Root g os B),
      Action.invoke c o ∈ ws → o ∈ catalog c ∧ ActualCorePort os.toFinset c := by
  induction h with
  | atRoot => intro c o ho; simp at ho
  | @child r a d p ys hCat hRest ih =>
    intro c o ho
    rcases List.mem_cons.mp ho with hNo|ho
    · cases hNo
    · rcases List.mem_cons.mp ho with hHere|hBelow
      · obtain ⟨rfl,rfl⟩ := Action.invoke.inj hHere
        exact ⟨hCat,hStart⟩
      · exact ih (actual_core_port_closed_by_named_child hinit os.toFinset r hStart a hCat
          a.2.property) c o hBelow

set_option maxHeartbeats 2500000 in
theorem ordinary_paired_child_keeps_parent_in_private_reroot
    (hinit : ∀ T∈os,Eligible g T)
    (c : Call Root g os B) (hc : ActualCorePort os.toFinset c)
    (o : Address Root g os B) (ho : o∈catalog c) (hDepth : o.1.history.back.length<B)
    (ban : Finset Offer) (hoff : o.2.val∉ban) (tag : HostEdge g) :
    let k := logicalPrivateReroot ban tag (nextCall o)
    let p := trimmedPresentType ban o.2 hoff
    ∃ e f : HostEdge g,e≠f ∧ k.focus={e,f} ∧ k.parent=some p ∧
      e.val∈faceEdges p.val ∧ f.val∈faceEdges p.val := by
  classical
  intro k p
  have hPair := actual_core_port_closed_by_named_child hinit os.toFinset c hc o ho
    o.2.property
  have hOldPa : (physicalCall (nextCall o)).parent=some o.2.val := rfl
  have hSpawn : (nextCall o).history.back=o.2::o.1.history.back := History.push_back_of_lt _ _ hDepth
  have heq : ordinaryPrivateTail ban (nextCall o).history.back=
      p::ordinaryPrivateTail ban o.1.history.back := by
    rw [hSpawn,ordinaryPrivateTail,dite_eq_right hoff]
  have hNewPa : k.parent=some p := by
    change (ordinaryPrivateTail ban (nextCall o).history.back).head?=some p
    rw [heq,List.head?_cons]
  have hNewFocus : k.focus=(nextCall o).focus :=
    logicalPrivateReroot_focus_after_start ban tag _ (by simp [heq])
  have hOnly : ¬∃ e : HostEdge g,(physicalCall (nextCall o)).focus={e.val} ∧
      ((physicalCall (nextCall o)).parent=none ∨ ∃ T,(physicalCall (nextCall o)).parent=some T ∧ T∈os.toFinset) := by
    rintro ⟨e,he,_⟩
    let P := actualPresentation Root g os B hinit
    have hF := P.childFocus c o ho
    change (physicalCall (nextCall o)).focus=faceEdges o.2.val\(physicalCall c).focus at hF
    have hMeet := Finset.card_sdiff_add_card_inter (faceEdges o.2.val) (physicalCall c).focus
    rw [←hF,he,Finset.card_singleton,faceEdges_card] at hMeet
    have hc' : (physicalCall c).focus.card≤2 := by
      rcases hc with ⟨v,hV,_⟩|⟨v,w,_,_,_,_,_,hV,_⟩
      · simp [hV]
      · rw [hV]
        exact (Finset.card_insert_le _ _).trans (by simp)
    have hInter := Finset.card_le_card (Finset.inter_subset_right :
      faceEdges o.2.val∩(physicalCall c).focus⊆(physicalCall c).focus)
    have hFull : faceEdges o.2.val∩(physicalCall c).focus=(physicalCall c).focus :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    rcases hc with ⟨v,hV,_⟩|⟨v,w,T,hvw,hv,hw,_,hV,hPT⟩
    · rw [hV,Finset.card_singleton] at hc'
      have ht : (physicalCall c).focus.card=1 := by simp [hV]
      omega
    · have hv' : v.val∈faceEdges o.2.val :=
        (Finset.mem_inter.mp (hFull.symm ▸ (show v.val∈(physicalCall c).focus by simp [hV]))).1
      have hw' : w.val∈faceEdges o.2.val :=
        (Finset.mem_inter.mp (hFull.symm ▸ (show w.val∈(physicalCall c).focus by simp [hV]))).1
      have hSame := offer_eq_of_two_edges hvw hv' hw' hv hw
      exact (catalog_mem.mp ho).2.1 (hPT.symm ▸ congrArg some hSame)
  rcases hPair with hPair|⟨e,f,T,hNe,he,hf,_,hF,hP⟩
  · exact (hOnly hPair).elim
  · have hSame : o.2.val=T := Option.some.inj (hOldPa.symm.trans hP)
    refine ⟨e,f,fun h=>hNe (congrArg Subtype.val h),?_,hNewPa,hSame.symm ▸ he,hSame.symm ▸ hf⟩
    rw [hNewFocus]
    ext v
    rw [←physicalFocus_mem_iff,show physicalFocus (nextCall o).focus=(physicalCall (nextCall o)).focus from rfl,
      hF]
    constructor
    · intro hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv ⊢
      exact hv.imp Subtype.ext Subtype.ext
    · intro hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv ⊢
      exact hv.imp (congrArg Subtype.val) (congrArg Subtype.val)

end
end JSP960.TrueFourCycle

