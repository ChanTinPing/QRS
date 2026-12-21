module

public import TrueFourCycleNativeLogicalCoreSplit
@[expose] public section

/-! The effective catalogue only removes named factors from off-core
callers. Such a factor cannot touch any resource of a genuinely
entered clean off-core caller. Thus every available catalogue agrees
before the first additional physical extra, without requiring the
later effective exploration to be physically clean. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem logical_effective_catalog_initial_eq
    (ban : Finset Offer) (c : Call Root g os B) (hc : c.history.back=[]) :
    logicalEffectiveCatalog ban c=catalog c := by
  simp [logicalEffectiveCatalog,hc,ordinaryPrivateTail]

set_option maxHeartbeats 1900000 in
theorem actual_clean_invocation_installs_equal_effective_catalog
    (hinit : ∀ T∈os,Eligible g T)
    {seed : Finset Edge} {seen : Finset ℕ}
    {xs : List (Action (Call Root g os B) (Address Root g os B))}
    {roots : Set (Call Root g os B)}
    (h : Chronology (actualPresentation Root g os B hinit) seen xs)
    (hc : Causal nextCall (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen xs=∅)
    {c : Call Root g os B} {o : Address Root g os B} (ho : Action.invoke c o∈xs) :
    logicalEffectiveCatalog ban (nextCall o)=catalog (nextCall o) := by
  classical
  let P := actualPresentation Root g os B hinit
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  by_cases hNamed : o.2.val∈ban
  · simp [logicalEffectiveCatalog,ordinaryPrivateTail_named_next_empty ban o hNamed]
  · have hOr := preplanted_clean_caller_core_or_outside P hHost h hc hCanon hAll hRoots
      os.toFinset (fun _=>List.mem_toFinset.mpr) hClean
    have hNot : ¬faceEdges (P.kind o)⊆seed := fun hn=>
      hNamed ((hBan _ (List.mem_toFinset.mp o.2.property)).mpr hn)
    have hnSeed := hOr.2.2.2.1 c o ho hNot
    unfold logicalEffectiveCatalog
    split
    · rfl
    · apply List.filter_eq_self.mpr
      intro a ha
      apply decide_eq_true
      intro haB
      obtain ⟨f,hf,hfT⟩ := (catalog_mem.mp ha).2.2
      exact hnSeed f hf ((hBan _ (List.mem_toFinset.mp a.2.property)).mp haB (mem_faceEdges.mpr hfT))

end
end JSP960.TrueFourCycle

