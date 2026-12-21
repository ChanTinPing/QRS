module

public import TrueFourCycleHigherOffNativeRankCellDebt
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- The actual least-isolated plan is unchanged after replaying the two swapped
jobs. Inactive rows need not retain any action and may use dummy slots. -/
theorem higher_off_native_plan_recomputes {O C : Type*} {os : List Offer} {W : ℕ}
    (kind : O→OfferType os) (r : OfferType os×Fin W→ℝ) (active : Finset (Fin 4))
    (shared : Fin W) (priv : Fin 4→Fin W) (catalog : C→List O) (next : O→C)
    (k : ℕ) (root : Fin 4→C) (t : ℝ) (picked : Fin 4) :
    let run := fun (z : OfferType os×Fin W→ℝ) (i : Fin 4) (b : Bool) =>
      timed (higherOffSelectedGet kind z (if b then priv i else shared)) catalog next k (root i) t
    let trace := fun z (j : Fin 4×Bool) => (run z j.1 j.2).1
    let mask := fun i => higherOffReadTable (fun o=>(kind o).val) (trace r) i false ∪
      higherOffReadTable (fun o=>(kind o).val) (trace r) i true
    higherOffLeastIsolated active mask=some picked →
    let plan := fun z => higherOffReplicaPlanFromTable (os:=os)
      (fun o=>(kind o).val) active shared priv (trace z)
    plan (r ∘ plan r)=plan r := by
  intro run trace mask pick plan
  obtain ⟨hPick,hTwo,hRest⟩ := higher_off_replay_actual_least_plan kind r active
    shared priv catalog next k root t picked pick
  apply higher_off_table_plan_active_support_congr _ active shared priv
  intro i hi
  have hEq (j : Fin 4) (b b' : Bool)
      (h : run (r ∘ plan r) j b = run r j b') :
      higherOffReadTable (fun o=>(kind o).val) (trace (r ∘ plan r)) j b =
      higherOffReadTable (fun o=>(kind o).val) (trace r) j b' := by
    unfold higherOffReadTable
    exact congrArg (fun p : List (Action C O)×Bool =>
      ((reads p.1).map (fun o=>(kind o).val)).toFinset) h
  by_cases h : i=picked
  · subst i
    rw [hEq picked false true hTwo.1,hEq picked true false hTwo.2,Finset.union_comm]
  · rw [hEq i false false (hRest i hi h false),hEq i true true (hRest i hi h true)]

#print axioms higher_off_native_plan_recomputes
end
end JSP960.TrueFourCycle
