module

public import TrueFourCycleNativePairedMarkerBlocks
@[expose] public section

/-! A first extra in the union of the actual stopped sweep and both
active effective ancestries is decoded once, against the full
preplanted core. No independent prefix payment is made for the
second active endpoint or for a not-yet-read part of the core. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation InvocationProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B n : ℕ}

set_option maxHeartbeats 1800000 in
theorem actual_append_declared_marker_blocks_chronological
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (seen : Finset ℕ) (D : ℕ)
    (hAll : within seen g.toFinset=seed) (roots : Set (Call Root g os B))
    (old : CatalogTape Root g os B)
    (hOld : Chronology (actualPresentation Root g os B hinit) seen old)
    (hCa : Causal nextCall (roots,∅) old)
    (markers : List (DeclaredMarkerBlock (Root:=Root) (g:=g) (os:=os) (B:=B) hinit seed D))
    (hRoots : ∀ m∈markers,m.start∈roots) :
    let all := old++markers.flatMap DeclaredMarkerBlock.actions
    Chronology (actualPresentation Root g os B hinit) seen all ∧ Causal nextCall (roots,∅) all := by
  let P := actualPresentation Root g os B hinit
  induction markers generalizing old with
  | nil => simpa using And.intro hOld hCa
  | cons m ms ih =>
    have hFront : coversFocus seen (P.data m.start).focus := by
      intro e he
      have he' : e∈within seen g.toFinset := hAll.symm ▸ m.startFocus he
      exact (Finset.mem_filter.mp he').2
    have hChron := hOld.append P (m.ancestry.gives_chronology _
      (hFront.mono (advance_extends P _ _)))
    have hR := (memory_extends P.next (roots,∅) old).1
      (hRoots m List.mem_cons_self)
    have hCaus := hCa.append (m.ancestry.gives_causal _ hR)
    simpa only [List.flatMap_cons,List.append_assoc] using
      ih (old++m.actions) hChron hCaus (fun M hM=>hRoots M (List.mem_cons_of_mem _ hM))

set_option maxHeartbeats 3500000 in
theorem actual_old_and_active_block_first_extra_chart
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (seen : Finset ℕ)
    (ban offers : Finset Offer)
    (hAll : within seen g.toFinset=seed)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hPos : 0<seed.card) (a : ℕ) (hSparse : ∀ U,(within U seed).card≤a*U.card)
    (hInitial : seen.card≤2*seed.card) (D : ℕ) (hD : D≤B)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hJs : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[])
    (roots : Set (Call Root g os B)) (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (old : CatalogTape Root g os B)
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (hCa : Causal nextCall (roots,∅) old)
    (markers : List (DeclaredMarkerBlock (Root:=Root) (g:=g) (os:=os) (B:=B) hinit seed D))
    (hStart : ∀ m∈markers,m.start∈roots)
    (hExtra : extraSnapshot (actualPresentation Root g os B hinit) seed seen
      (old++markers.flatMap DeclaredMarkerBlock.actions)≠∅) :
    ∃ (b j k : ℕ) (code : CappedShapeCode n seed.card b j k ((2*a+15)*1))
      (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge),
      j=0 ∧ k=1 ∧ b≤(2*a+15)*(D+1) ∧ marks.card≤2*a+15 ∧
      decodeCappedShape seed seen code=some (F,marks,X) ∧
      X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset := by
  classical
  let P := actualPresentation Root g os B hinit
  have hPre : Chronology P seen old := by
    obtain ⟨tail,hTail⟩ := hOld
    exact (hTail.symm ▸ mixedTrace_chronology P D Js seen hSeen).prefix P
  obtain ⟨hFullCh,hFullCa⟩ := actual_append_declared_marker_blocks_chronological hinit seed seen D hAll
    roots old hPre hCa markers hStart
  have hLoc := actual_old_prefix_and_declared_markers_have_local_bounds hinit seed seen D Js
    hSeen hJs old hOld markers
  let xs := old++markers.flatMap DeclaredMarkerBlock.actions
  have hD' c o (h : Action.invoke c o∈xs) := (hLoc xs ⟨[],by simp [xs]⟩ c o h).2
  exact actual_bounded_clean_first_extra_chart hinit seed seen ban offers hAll xs roots hFullCh
    hFullCa hCanon hN hRoots hBan hPos a hSparse hInitial D hD' (fun c o h=>(hD' c o h).trans_le hD)
    (fun p hp c o h=>(hLoc p hp c o h).1) (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hExtra))

end
end JSP960.TrueFourCycle

