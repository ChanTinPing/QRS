module

public import TrueFourCycleHigherOffActualTypedBit
public import TrueFourCycleActualTimedMeasurability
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

private theorem higher_off_measurable_list_strict {X I : Type*} [MeasurableSpace X] [Countable I]
    (get : X→I→ℝ) (hg : ∀ u,Measurable (fun x => get x u)) (l : List I) :
    MeasurableSet {x | l.Pairwise (fun a b => get x b<get x a)} := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.pairwise_cons,Set.ofPred_and,Set.ofPred_forall]
    refine .inter ?_ ih
    apply MeasurableSet.iInter
    intro b
    by_cases hb : b∈l
    · simpa [hb] using measurableSet_lt (hg b) (hg a)
    · simp [hb]

theorem higher_off_raw_replica_priority_measurable {W : ℕ} (os : List Offer) (pick : Offer→Fin W) (T : Offer) :
    Measurable (fun x : OfferType os×Fin W→ℝ => rawReplicaPriority os x pick T) := by
  by_cases h : T∈os.toFinset
  · simpa only [rawReplicaPriority,dite_eq_left h] using
      (measurable_pi_apply ((⟨T,h⟩ : OfferType os),pick T) :
        Measurable (fun x : OfferType os×Fin W→ℝ => x (⟨T,h⟩,pick T)))
  · simp only [rawReplicaPriority,dite_eq_right h]
    exact measurable_const

theorem higher_off_actual_clock_guard_measurable (os : List Offer) (k W : ℕ) (hW : 0<W) :
    MeasurableSet {x : OfferType os×Fin W→ℝ | higherOffTerminalClockGate k x} := by
  classical
  let Y := OfferType os×Fin W→ℝ
  have hRaw (pick : Offer→Fin W) :
      MeasurableSet {x : Y | rawOfferWalkWithin os.toFinset (rawReplicaPriority os x pick) k} := by
    simp only [rawOfferWalkWithin,Set.ofPred_exists,Set.ofPred_and]
    apply MeasurableSet.iUnion
    intro l
    refine .inter (MeasurableSet.const _) (.inter (MeasurableSet.const _) (.inter (MeasurableSet.const _) ?_))
    exact higher_off_measurable_list_strict _ (higher_off_raw_replica_priority_measurable os pick) l
  let lift (f : OfferType os→Fin W) (T : Offer) : Fin W :=
    if h : T∈os.toFinset then f ⟨T,h⟩ else ⟨0,hW⟩
  have hE (x : Y) :
      (∀ pick : Offer→Fin W,¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os x pick) k) ↔
        (∀ f : OfferType os→Fin W,¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os x (lift f)) k) := by
    refine ⟨fun H f => H _,fun H pick => ?_⟩
    have hEq : rawReplicaPriority os x pick = rawReplicaPriority os x (lift fun u => pick u.val) := by
      funext U
      by_cases hu : U∈os.toFinset
      · simp only [rawReplicaPriority,lift,dite_eq_left hu]
      · simp only [rawReplicaPriority,dite_eq_right hu]
    rw [hEq]
    exact H (fun u => pick u.val)
  simp only [higherOffTerminalClockGate,hE,Set.ofPred_and,Set.ofPred_forall]
  refine .inter ?_ (.inter ?_ (MeasurableSet.iInter (fun f => (hRaw (lift f)).compl)))
  · unfold Function.Injective
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro u
    apply MeasurableSet.iInter
    intro v
    by_cases h : u=v
    · simp [h]
    · simp only [h,imp_false]
      exact (measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v)).compl
  · exact MeasurableSet.iInter (fun i=>measurableSet_Icc.preimage (measurable_pi_apply i))

theorem higher_off_actual_fixed_excess_measurable {Root : Type*} [Fintype Root]
    {g : Graph} {os : List Offer} {B s : ℕ} (hinit : ∀ T∈os,Eligible g T)
    (root : Fin s→Call Root g os B) (k : ℕ) (seed : Finset Edge) (seen : Finset ℕ) :
    let P := actualPresentation Root g os B hinit
    MeasurableSet {x : OfferType os×Fin (s+1)→ℝ |
      2≤(extraSnapshot P seed seen (mixedTrace P k (higherOffPhysicalJobs root x))).card} := by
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
  convert h.event (fun xs=>2≤(extraSnapshot P seed seen xs).card) using 1
  ext x
  simp [Js,higherOffPhysicalJobs,List.map_ofFn,Set.mem_ofPred_eq,Function.comp_def]
  rfl

#print axioms higher_off_actual_fixed_excess_measurable
#print axioms higher_off_actual_clock_guard_measurable
end
end JSP960.TrueFourCycle
