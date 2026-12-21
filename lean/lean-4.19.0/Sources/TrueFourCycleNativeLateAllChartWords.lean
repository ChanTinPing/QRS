module

public import TrueFourCycleNativeLateOldIntrinsicTags
public import TrueFourCycleNativeLateDecodedInteriorKey
@[expose] public section

/-! The entire old roster of a stopped shape, rather than only the
exterior pivot's own word, comes from actual physical marker
prefixes. The fixed cutoff program supplies the required local
phase and capacity data for each registered endpoint. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 5600000 in
theorem all_chart_mark_words_are_original_old_reads
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (D : ℕ) (hD : D≤B) (hB : 0<B)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hRoots : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] ∧ J.root.parent=none)
    (old : CatalogTape Root g os B)
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (hCh : Chronology (actualPresentation Root g os B hinit) seen old)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen old=∅)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (rows : Finset (ℕ×Edge)) (marks : Finset Edge) (fallback : HostEdge g) :
    let P := actualPresentation Root g os B hinit
    let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
    let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
      fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
    let L := hCh.birthLog P hHost hCanon hs
    retainedPhysicalBirthRows L marks=rows → marks⊆L.ordinary →
    (∀ a∈marks,RegisteredPortWord L ban a
      (decodedOldRosterWord (os:=os) seed ban rows marks a).reverse) ∧
    (∀ a∈marks,decodedOldRosterWord (os:=os) seed ban rows marks a≠[] →
      OldPrivateReadWord seed ban
        (decodedOldRosterAttachment (os:=os) seed ban rows marks fallback a) old
        (decodedOldRosterWord (os:=os) seed ban rows marks a)) := by
  classical
  intro P hs hHost L hRows hMarks
  let roots := range (fun j : Fin Js.length=>Js[j.val].root)
  have hCa : Causal nextCall (roots,∅) old := by
    obtain ⟨tail,hTail⟩ := hOld
    apply (hTail.symm ▸ mixedTrace_causal P D Js (roots,∅) ?_).prefix
    intro J hJ
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hJ
    exact ⟨⟨i,hi⟩,congrArg MixedJob.root he⟩
  have hR : ∀ c∈roots,(physicalCall c).focus⊆seed := by
    rintro _ ⟨i,rfl⟩
    exact (hRoots _ (List.getElem_mem i.isLt)).1
  have hWord : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] :=
    fun J hJ=>⟨(hRoots J hJ).1,(hRoots J hJ).2.1⟩
  have hBounds := actual_old_prefix_and_declared_markers_have_local_bounds hinit seed seen D Js
    hSeen hWord old hOld []
  have hDepth (c : Call Root g os B) (o : Address Root g os B) (ho : Action.invoke c o∈old) :
      c.history.back.length<D := by
    simp only [List.flatMap_nil,List.append_nil] at hBounds
    exact (hBounds old List.prefix_rfl c o ho).2
  have hBlock := actual_mixed_prefix_cut_blocks P D Js hOld seen
    (fun j=>hSeen _ (List.getElem_mem j.isLt))
  have hLocal (c : Call Root g os B) (o : Address Root g os B) (ho : Action.invoke c o∈old) :
      ∃ r localTrace,localTrace⊆old ∧ (physicalCall r).focus⊆seed ∧ r.history.back=[] ∧
        r.parent=none ∧ Causal nextCall ({r},∅) localTrace ∧ Action.invoke c o∈localTrace := by
    obtain ⟨j,hj⟩ := (hBlock.1 _).mp ho
    have hr := hRoots _ (List.getElem_mem j.isLt)
    exact ⟨Js[j.val].root,_,fun _ hz=>(hBlock.1 _).mpr ⟨j,hz⟩,
      hr.1,hr.2.1,hr.2.2,hBlock.2.2.2 j,hj⟩
  have hActual := actual_old_resource_has_bounded_word_with_literally_read_end hinit seed seen ban old
    roots hCh hCa hCanon hAll hR hBan hClean hDepth hLocal hB
    (fun c o ho=>(hDepth c o ho).trans_le hD)
  have hAllWords (a : Edge) (ha : a∈marks) :
      ∃ w : List (OfferType (trimOffers os ban)),RegisteredPortWord L ban a w ∧
        (w=[] ∨ ∃ e : HostEdge g,OldPrivateReadWord seed ban e old w.reverse) := by
    obtain ⟨w,hw,_,hRead⟩ := hActual a (L.ordinaryWithin (hMarks ha))
    exact ⟨w,hw,hRead⟩
  exact actual_chart_recovers_all_old_mark_words_and_tags L ban old rows marks fallback hRows hMarks hAllWords

end
end JSP960.TrueFourCycle
