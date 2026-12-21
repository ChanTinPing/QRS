module

public import TrueFourCycleNativeAppendedMarkerBlocks
public import TrueFourCycleNativePairedPricedTrail
@[expose] public section

/-! Several alternating active paths can be appended to the same old
real prefix to close the spatial support. This labels every invocation
in the attached route as a genuine local *catalogue* continuation,
without misidentifying it with a physically timed old invocation. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation InvocationProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

abbrev CatalogTape (Root : Type*) (g : Graph) (os : List Offer) (B : ℕ) :=
  List (Action (Call Root g os B) (Address Root g os B))

structure DeclaredMarkerBlock (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (D : ℕ) where
  start : Call Root g os B
  last : Call Root g os B
  pivot : Address Root g os B
  actions : CatalogTape Root g os B
  ancestry : CatalogReadAncestry (actualPresentation Root g os B hinit) start last pivot actions
  startFocus : (physicalCall start).focus⊆seed
  startWord : start.history.back=[]
  capacity : actions.length/2≤D

theorem DeclaredMarkerBlock.prefix_contains_local_block
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (D : ℕ)
    (M : DeclaredMarkerBlock (Root:=Root) (g:=g) (os:=os) (B:=B) hinit seed D)
    (p : CatalogTape Root g os B) (hP : p<+:M.actions)
    (c : Call Root g os B) (o : Address Root g os B) (h : Action.invoke c o∈p) :
    LocalCallBlock seed p c o ∧ c.history.back.length<D := by
  obtain ⟨after,hAfter⟩ := hP
  have hC : Causal nextCall ({M.start},∅) p :=
    (hAfter.symm ▸ M.ancestry.gives_causal ({M.start},∅) rfl).prefix
  have hB := M.ancestry.invoked_history_lt_word_depth hinit c o
    ((show p<+:M.actions from ⟨after,hAfter⟩).subset h)
  rw [M.startWord,List.length_nil,Nat.add_zero] at hB
  exact ⟨⟨M.start,p,fun _ h=>h,M.startFocus,M.startWord,hC,h⟩,hB.trans_le M.capacity⟩

theorem propagation_of_local_invocation_bounds
    (seed : Finset Edge) (D : ℕ) (left right : CatalogTape Root g os B)
    (hLeft : ∀ p,p<+:left→∀ c o,Action.invoke c o∈p→
      LocalCallBlock seed p c o ∧ c.history.back.length<D)
    (hRight : ∀ p,p<+:right→∀ c o,Action.invoke c o∈p→
      LocalCallBlock seed p c o ∧ c.history.back.length<D) :
    ∀ p,p<+:left++right→∀ c o,Action.invoke c o∈p→
      LocalCallBlock seed p c o ∧ c.history.back.length<D := by
  intro p hP c o hA
  rcases List.prefix_or_prefix_of_prefix hP (show left<+:left++right from ⟨right,rfl⟩) with h|h
  · exact hLeft _ h _ _ hA
  · obtain ⟨rest,hrest⟩ := h
    obtain ⟨after,ha⟩ := hP
    have hR : rest<+:right := by
      refine ⟨after,List.append_cancel_left (as:=left) ?_⟩
      rw [←List.append_assoc,hrest,ha]
    rcases List.mem_append.mp (hrest.symm ▸ hA : Action.invoke c o∈left++rest) with hm|hm
    · have h := hLeft left ⟨[],by simp⟩ c o hm
      exact ⟨h.1.mono (hrest ▸ List.subset_append_left left rest),h.2⟩
    · have h := hRight rest hR c o hm
      exact ⟨h.1.mono (hrest ▸ List.subset_append_right left rest),h.2⟩

set_option maxHeartbeats 1700000 in
theorem actual_old_prefix_and_declared_markers_have_local_bounds
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (seen : Finset ℕ) (D : ℕ)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hRoots : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[])
    (old : CatalogTape Root g os B)
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (markers : List (DeclaredMarkerBlock (Root:=Root) (g:=g) (os:=os) (B:=B) hinit seed D)) :
    ∀ p,p<+:old++markers.flatMap DeclaredMarkerBlock.actions→
      ∀ c o,Action.invoke c o∈p→LocalCallBlock seed p c o ∧ c.history.back.length<D := by
  let P := actualPresentation Root g os B hinit
  apply propagation_of_local_invocation_bounds
  · intro p hp c o ho
    obtain ⟨hMem,hLocal,_,hCa⟩ := actual_mixed_prefix_cut_blocks P D Js (hp.trans hOld) seen
      (fun j=>hSeen _ (List.getElem_mem j.isLt))
    let part := cutMixedJobBlocks P D Js p.length
    obtain ⟨j,hj⟩ := (hMem _).mp ho
    have hIn : ∀ x∈part j,x∈p := fun x hx=>(hMem x).mpr ⟨j,hx⟩
    have hR := hRoots _ (List.getElem_mem j.isLt)
    have hDepth := actual_timed_invoked_history_lt_start_add_fuel Js[j.val].get D Js[j.val].root
      Js[j.val].cutoff ((hLocal j).subset hj)
    simp only [hR.2,List.length_nil,Nat.add_zero] at hDepth
    exact ⟨⟨Js[j.val].root,part j,hIn,hR.1,hR.2,hCa j,hj⟩,hDepth⟩
  · induction markers with
    | nil =>
      intro p hp c o h
      obtain rfl := List.prefix_nil.mp hp
      simp at h
    | cons M Ms ih =>
      exact propagation_of_local_invocation_bounds seed D M.actions _
        (M.prefix_contains_local_block hinit seed D) ih

end
end JSP960.TrueFourCycle

