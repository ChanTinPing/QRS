module

public import TrueFourCycleActualTimedMeasurability
@[expose] public section

/-! Named excess and raw depth are measurable on the genuine finite
clock table, with no conditioning on the diagnostic defining a clock
law. Root capacities and ordered read/invoke histories stay intact. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open MeasureTheory Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

local instance : Countable Offer :=
  Function.Injective.countable (f:=fun a : Offer => (a.a,a.b,a.c))
    (by intro a b h; cases a; cases b; simp_all)

private theorem measurableSet_list_strict {X I : Type*} [MeasurableSpace X] [Countable I]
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

theorem rawReplicaPriority_measurable (os : List Offer) (pick : Offer→Fin 2) (T : Offer) :
    Measurable (fun x : OfferType os×Fin 2→ℝ => rawReplicaPriority os x pick T) := by
  by_cases h : T∈os.toFinset
  · simpa only [rawReplicaPriority,dite_eq_left h] using
      (measurable_pi_apply ((⟨T,h⟩ : OfferType os),pick T) :
        Measurable (fun x : OfferType os×Fin 2→ℝ => x (⟨T,h⟩,pick T)))
  · simp only [rawReplicaPriority,dite_eq_right h]
    exact measurable_const

theorem measurableSet_seedSixRaw (os : List Offer) (k : ℕ) :
    MeasurableSet {x | seedSixRaw os k x} := by
  classical
  let Y := OfferType os×Fin 2→ℝ
  have hRaw (pick : Offer→Fin 2) :
      MeasurableSet {x : Y | rawOfferWalkWithin os.toFinset (rawReplicaPriority os x pick) k} := by
    simp only [rawOfferWalkWithin,Set.ofPred_exists,Set.ofPred_and]
    apply MeasurableSet.iUnion
    intro l
    refine .inter (MeasurableSet.const _) (.inter (MeasurableSet.const _) (.inter (MeasurableSet.const _) ?_))
    exact measurableSet_list_strict _ (rawReplicaPriority_measurable os pick) l
  let lift (f : OfferType os→Fin 2) (T : Offer) : Fin 2 :=
    if h : T∈os.toFinset then f ⟨T,h⟩ else 0
  have hE (x : Y) :
      (∀ pick : Offer→Fin 2,¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os x pick) k) ↔
        (∀ f : OfferType os→Fin 2,¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os x (lift f)) k) := by
    refine ⟨fun H f => H _,fun H pick => ?_⟩
    have hEq : rawReplicaPriority os x pick = rawReplicaPriority os x (lift fun u => pick u.val) := by
      funext U
      by_cases hu : U∈os.toFinset
      · simp only [rawReplicaPriority,lift,dite_eq_left hu]
      · simp only [rawReplicaPriority,dite_eq_right hu]
    rw [hEq]
    exact H (fun u => pick u.val)
  simp only [seedSixRaw,hE,Set.ofPred_and,Set.ofPred_forall]
  refine .inter ?_ (MeasurableSet.iInter (fun f => (hRaw (lift f)).compl))
  unfold Function.Injective
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro u
  apply MeasurableSet.iInter
  intro v
  by_cases h : u=v
  · simp [h]
  · simp only [h,imp_false]
    exact (measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v)).compl

private theorem actual_six_jobs_well_measured {Root : Type*} [Fintype Root]
    {g : Graph} {os : List Offer} {B q : ℕ} (hi : ∀ T ∈ os,Eligible g T)
    (label : Fin q ≃ OfferType os) (i : Fin q)
    (a b c : Call Root g os B) (t₁ t₂ t₃ : ℝ) :
    let _P := actualPresentation Root g os B hi
    ∃ Js : List ((OfferType os×Fin 2→ℝ)→MixedJob (Address Root g os B) (Call Root g os B) ℝ),
      (∀ x,Js.map (fun J => J x)=actualSixCanonicalJobs hi label i x a b c t₁ t₂ t₃) ∧
      (∀ J∈Js,∀ o,Measurable (fun x => (J x).get o)) ∧
      (∀ J∈Js,∃ c',∀ x,(J x).root=c') ∧
      (∀ J∈Js,Measurable (fun x => (J x).cutoff)) := by
  intro P
  let roots : Fin 6→Call Root g os B := ![a,a,b,b,c,c]
  let times : Fin 6→ℝ := ![t₁,t₁,t₂,t₂,t₃,t₃]
  let make (j : Fin 6) (x : OfferType os×Fin 2→ℝ) :
      MixedJob (Address Root g os B) (Call Root g os B) ℝ :=
    ⟨rawReplicaPriority os x (sixBracePick label i j) ∘ P.kind,roots j,times j⟩
  refine ⟨(List.finRange 6).map make,?_,?_,?_,?_⟩
  · intro x
    apply List.ext_getElem
    · simp only [List.length_map,List.length_finRange,actualSixCanonicalJobs_length]
    · intro k hk₁ hk₂
      have hkn : k<6 := by simpa only [List.length_map,List.length_finRange] using hk₁
      let j : Fin 6 := ⟨k,hkn⟩
      simp only [List.getElem_map,List.getElem_finRange]
      have hJ : ∀ j : Fin 6,
          make j x = (actualSixCanonicalJobs hi label i x a b c t₁ t₂ t₃)[j.val]'(by simpa only [actualSixCanonicalJobs_length] using j.isLt) := by
        intro v
        have hGet' := six_brace_jobs_are_exactly_rawReplica P label i x a b c t₁ t₂ t₃ v
        fin_cases v <;> simp_all [make,roots,times,actualSixCanonicalJobs,mixedActualBraceJobs] <;> exact hGet'.symm
      exact hJ j
  · intro J hJ o
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hJ
    exact rawReplicaPriority_measurable os _ _
  · intro J hJ
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hJ
    exact ⟨roots j,fun _ => rfl⟩
  · intro J hJ
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hJ
    exact measurable_const

theorem measurableSet_native_six_excess {Root : Type*} [Fintype Root]
    {g : Graph} {os : List Offer} {B q : ℕ} (hi : ∀ T ∈ os,Eligible g T)
    (label : Fin q ≃ OfferType os) (i : Fin q)
    (a b c : Call Root g os B) (t₁ t₂ t₃ : ℝ) (k : ℕ)
    (seed : Finset Edge) (seen : Finset ℕ) (test : ℕ→Prop) :
    let P := actualPresentation Root g os B hi
    MeasurableSet {x | test (extraSnapshot P seed seen
      (mixedTrace P k (actualSixCanonicalJobs hi label i x a b c t₁ t₂ t₃))).card} := by
  intro P
  obtain ⟨J,hJ,hGet,hRoot,hTime⟩ := actual_six_jobs_well_measured hi label i a b c t₁ t₂ t₃
  have hF := actual_mixed_trace_measurable P k J hGet hRoot hTime
  have hE : MeasurableSet {x | test (extraSnapshot P seed seen (mixedTrace P k (J.map fun f => f x))).card} :=
    hF.event (fun ts => test (extraSnapshot P seed seen ts).card)
  simpa only [hJ] using hE

end
end JSP960.TrueFourCycle

