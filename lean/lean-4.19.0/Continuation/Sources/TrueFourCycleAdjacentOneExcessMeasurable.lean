module

-- Uncompiled: threshold-one event on exactly the actual coupled replica tape.
public import TrueFourCycleHigherOffActualGateMeasurable
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open MeasureTheory Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance : Countable Offer :=
  Function.Injective.countable (f:=fun a : Offer => (a.a,a.b,a.c))
    (by intro a b h; cases a; cases b; simp_all)

theorem adjacent_actual_first_excess_measurable {Root : Type*} [Fintype Root]
    {g : Graph} {os : List Offer} {B s : ℕ} (hinit : ∀ T∈os,Eligible g T)
    (root : Fin s→Call Root g os B) (k : ℕ) (seed : Finset Edge) (seen : Finset ℕ) :
    let P := actualPresentation Root g os B hinit
    MeasurableSet {x : OfferType os×Fin (s+1)→ℝ |
      1≤(extraSnapshot P seed seen (mixedTrace P k (higherOffPhysicalJobs root x))).card} := by
  intro P
  let X := OfferType os×Fin (s+1)→ℝ
  let Js : List (X→MixedJob (Address Root g os B) (Call Root g os B) ℝ) :=
    List.ofFn (fun i : Fin (s+s)=>fun x=>higherOffPhysicalJob root x i)
  have hGet (J : X→MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J∈Js)
      (o : Address Root g os B) : Measurable (fun x=>(J x).get o) := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hJ
    exact higher_off_raw_replica_priority_measurable os (fun _=>higherOffReplicaIndex s i) o.2.val
  have hRoot (J : X→MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J∈Js) :
      ∃ c,∀ x,(J x).root=c := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hJ
    exact ⟨root (higherOffRootIndex s i),fun _=>rfl⟩
  have hCut (J : X→MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J∈Js) :
      Measurable (fun x=>(J x).cutoff) := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hJ
    exact measurable_const
  have h := actual_mixed_trace_measurable P k Js hGet hRoot hCut
  convert h.event (fun xs=>1≤(extraSnapshot P seed seen xs).card) using 1
  ext x
  simp only [Js,higherOffPhysicalJobs,List.map_ofFn,Function.comp_def,Set.mem_ofPred_eq]
  rfl

#print axioms adjacent_actual_first_excess_measurable
end
end JSP960.TrueFourCycle
