module

public import TrueFourCycleNativeLateOldBranchDrop
public import TrueFourCycleNativePredictableLogicalScope
@[expose] public section

/-! On the literal clean old prefix, different nonempty tagged
stems yield disjoint paying physical foci. This completes the old
per-row disjointness behind the fork budget, without assuming distinct
full historical call addresses imply distinct foci. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem logical_port_eq_of_equal_nonempty_private_histories
    (seed : Finset Edge) (ban : Finset Offer) (o p : Address Root g os B)
    (h : ordinaryPrivateTail ban o.1.history.back=ordinaryPrivateTail ban p.1.history.back)
    (hn : ordinaryPrivateTail ban p.1.history.back≠[]) :
    logicalSeedPort seed ban o=logicalSeedPort seed ban p := by
  classical
  have he : earliestLogicalFace ban o=earliestLogicalFace ban p := by
    unfold earliestLogicalFace
    rw [h]
    cases hc : (ordinaryPrivateTail ban p.1.history.back).getLast? with
    | none => exact (hn (List.getLast?_eq_none_iff.mp hc)).elim
    | some a => rfl
  unfold logicalSeedPort
  rw [he]

set_option maxHeartbeats 3300000 in
theorem actual_old_rows_with_distinct_nonempty_tagged_stems_disjoint
    (hinit : ∀ T∈os,Eligible g T)
    {seed : Finset Edge} {seen : Finset ℕ}
    {old : CatalogTape Root g os B} {roots : Set (Call Root g os B)}
    (h : Chronology (actualPresentation Root g os B hinit) seen old)
    (hc : Causal nextCall (roots,∅) old)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen old=∅)
    (r : Bool→Call Root g os B) (ys : Bool→CatalogTape Root g os B)
    (hR : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hWord : ∀ j,(r j).history.back=[])
    (hLocal : ∀ j,Causal nextCall ({r j},∅) (ys j))
    (hSub : ∀ j,ys j⊆old)
    (hDepth : ∀ j c o,Action.invoke c o∈ys j→c.history.back.length<B)
    (o : Bool→Address Root g os B)
    (hRead : ∀ j,Action.read (o j).1 (o j)∈ys j)
    (e : Bool→HostEdge g)
    (hPort : ∀ j,logicalSeedPort seed ban (o j)=some (e j))
    (hNonempty : ordinaryPrivateTail ban (o true).1.history.back≠[])
    (hStems : (e false,privateCallWord ban (o false).1)≠(e true,privateCallWord ban (o true).1)) :
    Disjoint (physicalCall (o false).1).focus (physicalCall (o true).1).focus := by
  classical
  have hF (j : Bool) := (actual_clean_caller_has_canonical_word hinit h hc (hSub j) hCanon hAll
    hRoots ban hBan hClean (r j) (hR j) (hWord j) (hLocal j) (hDepth j)
    (o j).1 (o j) (hRead j)).1
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have hTail := (hF false a ha).unique (hF true a hb) rfl
  have hKey := logical_port_eq_of_equal_nonempty_private_histories seed ban (o false) (o true) hTail hNonempty
  rw [hPort,hPort] at hKey
  exact hStems (Prod.ext (Option.some.inj hKey) (congrArg List.reverse hTail))

end
end JSP960.TrueFourCycle
