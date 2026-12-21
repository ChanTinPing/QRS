module

public import TrueFourCycleGeometryAndTypeOwnerStop
public import TrueFourCycleMarkedLedgerCompiler
@[expose] public section

/-! The two-stop measure change retains every actual root bit, not
just the physical marker history. This is the finite signed kernel
for a genuine marked brace, before paying for bad histories. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C Rep : Type*} {g : Graph} {os : List Offer}

def finiteTimedHistoryBits (P : Presentation O C g os) (core : Finset Offer)
    (kind : O→OfferType os) (owner : O→HostEdge g) (D : ℕ) :
    List (OwnedTimedJob O C Rep)→AnnotatedProgram (FiniteOwnedKey g os Rep) ℝ (Action C O) (List Bool)
  | [] => .stop []
  | J::Js => (finiteTimedJob P core kind owner D J).bind (fun b =>
      (finiteTimedHistoryBits P core kind owner D Js).bind (fun bs=>.stop (b::bs)))

theorem finite_timed_history_actual_ledger_and_bits
    (P : Presentation O C g os) (core : Finset Offer)
    (kind : O→OfferType os) (owner : O→HostEdge g) (D : ℕ)
    (Js : List (OwnedTimedJob O C Rep)) (get : FiniteOwnedKey g os Rep→ℝ) :
    let f (J : OwnedTimedJob O C Rep) := timed
      (fun o=>get (finiteOwnedKey core (kind o) (owner o) (J.slot o))) P.catalog P.next D J.root J.horizon
    (finiteTimedHistoryBits P core kind owner D Js).run get =
      (Js.flatMap (fun J=>(f J).1), Js.map (fun J=>(f J).2)) := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    simp only [finiteTimedHistoryBits,AnnotatedProgram.run_bind,finiteTimedJob,
      AnnotatedProgram.run,relabel_runs,annotatedTimed_runs, ih,Function.comp_def,List.flatMap_cons,
      List.map_cons,List.append_nil]

theorem finite_timed_history_bits_observed_fibers
    {X : Type*} [MeasurableSpace X] [Fintype O] [Countable C] [Fintype Rep]
    (P : Presentation O C g os) (core : Finset Offer) (kind : O→OfferType os) (owner : O→HostEdge g)
    (D : ℕ) (Js : List (OwnedTimedJob O C Rep))
    (get : X→FiniteOwnedKey g os Rep→ℝ) (hGet : ∀ u,Measurable (fun x=>get x u)) :
    MeasurableFibers (fun x=>(finiteTimedHistoryBits P core kind owner D Js).observedRun (get x)) := by
  induction Js with
  | nil => exact MeasurableFibers.const ([],[])
  | cons J Js ih =>
    let key := fun o=>finiteOwnedKey core (kind o) (owner o) (J.slot o)
    let user := fun x o=>get x (key o)
    let chunk (x : X) := (finiteTimedJob P core kind owner D J).observedRun (get x)
    let after (x : X) := (finiteTimedHistoryBits P core kind owner D Js).observedRun (get x)
    have hCore := timed_fibers user (fun o=>hGet (key o)) P.catalog P.next
      D J.root (fun _=>J.horizon) measurable_const
    have hh := hCore.comp (fun e=>((e.1.map tagTimedAction).map
      (Sum.map id (fun p=>(key p.1,p.2))),e.2))
    have hJ : MeasurableFibers chunk := by
      simpa only [chunk,finiteTimedJob,observedRun_relabel,annotatedTimed_observed,key,user,Function.comp_def] using hh
    have h := hJ.select (fun a x=>(a.1++(after x).1,a.2::(after x).2))
      (fun a=>ih.comp (fun b=>(a.1++b.1,a.2::b.2)))
    simpa only [finiteTimedHistoryBits,observedRun_bind,observedRun,List.append_nil,chunk,after,Function.comp_def] using h

def actualMarkedGeometryGuard (P : Presentation O C g os) (seed : Finset Edge) (seen : Finset ℕ)
    (cap : ℕ) (pref : List (Action C O)) (a : Action C O) : Bool :=
  decide (cap≤(extraSnapshot P seed seen (pref++[a])).card)

def signedCompletedSixWorlds {Q E : Type*} :
    List E×((List Bool⊕E)⊕((Q×E)×(Q×E)))→ℝ
  | (_, .inl (.inl bits)) => braceBitsScore (ledgerBraceBits bits)
  | _ => 0

theorem actual_finite_signed_geometry_type_stop
    [Fintype O] [Countable C] [Fintype Rep] [DecidableEq Rep]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (P : Presentation O C g os) (core : Finset Offer) (kind : O→OfferType os) (owner : O→HostEdge g)
    (D : ℕ) (Js : List (OwnedTimedJob O C Rep)) (seed : Finset Edge) (seen : Finset ℕ) (cap : ℕ) :
    let U := finiteTimedHistoryBits P core kind owner D Js
    let S := (U.stopAtMarkerGuard (actualMarkedGeometryGuard P seed seen cap) []).stopWithGroupOwner
      Prod.fst Prod.fst (fun _=>none)
    (∫ x : Tape (FiniteOwnedKey g os Rep) (FinitePhysicalKey os Rep) ℝ,
      signedCompletedSixWorlds (S.run (fun q=>x (.inr (finitePhysicalKey q)))) ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x : Tape (FiniteOwnedKey g os Rep) (FinitePhysicalKey os Rep) ℝ,
        signedCompletedSixWorlds (S.run (fun q=>x (.inl q))) ∂(PriorityClockLaw.clockMeasure μ) := by
  classical
  intro U S
  exact exact_geometry_and_type_ownership_stopped_signed μ Prod.fst Prod.fst finitePhysicalKey
    (fun a b h=>show a.1.1=b.1.1 from congrArg (fun x : FinitePhysicalKey os Rep=>x.1) h)
    (fun a b h h' =>Prod.ext h (show a.2=b.2 from congrArg (fun x : FinitePhysicalKey os Rep=>x.2) h'))
    U _ signedCompletedSixWorlds
    (finite_timed_history_bits_observed_fibers P core kind owner D Js _ (fun _=>measurable_pi_apply _))
    (finite_timed_history_bits_observed_fibers P core kind owner D Js _ (fun _=>measurable_pi_apply _))

end
end JSP960.TrueFourCycle

