module

public import CriticalQueryTrueResidualSimplePathsActualMassCapped
public import TerminalDegreePrivateScoutGrid
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory Set CriticalQuery CriticalQuery.Predictable
open TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits Eager
open BookPrivateCavity PreparedCalibration PriorityClockLaw
open scoped Classical List ENNReal
noncomputable section
universe u
variable {R I : Type u} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

def p3PriorityPlan {V : Type*} [LinearOrder V] (fuel : ℕ) (t : V) :
    List (Call R g os L)→Program (Event (Address R g os L)) V Bool
  | [] => .stop true
  | c::rest =>
    bind (degreeInstrumentedScanner (fun o=>catalog (nextCall o)) fuel t (catalog c))
      (fun x=>bind (p3PriorityPlan fuel t rest) (fun y=>.stop (x && y)))

theorem p3_priority_plan_real (fuel : ℕ) (t : ℝ) (cs : List (Call R g os L)) :
    p3PriorityPlan fuel t cs=p3InstrumentedPlan fuel (cs.map (fun c=>(c,t))) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [p3PriorityPlan,p3InstrumentedPlan,ih]

theorem p3_priority_plan_run_comparison {V W : Type*} [LinearOrder V] [LinearOrder W]
    (cs : List (Call R g os L)) (fuel : ℕ)
    (x : Event (Address R g os L)→V) (y : Event (Address R g os L)→W) (t : V) (s : W)
    (hOrd : ∀ a b,x (Event.read a)<x (Event.read b)↔y (Event.read a)<y (Event.read b))
    (hCut : ∀ a,x (Event.read a)<t↔y (Event.read a)<s) :
    (p3PriorityPlan fuel t cs).run x=(p3PriorityPlan fuel s cs).run y := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [p3PriorityPlan,run_bind,Program.run,degree_instrumented_scanner_run,ih]
    have h := canonical_degree_visits_comparison c (fun o=>x (Event.read o)) (fun o=>y (Event.read o))
      hOrd fuel t s hCut
    change scannerVisits _ _ _ _ _ = scannerVisits _ _ _ _ _ at h
    rw [h]

theorem p3_private_plan_rank_congr {V W : Type*} [LinearOrder V] [LinearOrder W]
    [DecidableEq ((OfferType os)⊕(I×Address R g os L))]
    (i : I) (cs : List (Call R g os L)) (fuel J : ℕ)
    (x : Event (Address R g os L)→V) (y : Event (Address R g os L)→W) (t : V) (s : W)
    (hOrd : ∀ a b,x (Event.read a)<x (Event.read b)↔y (Event.read a)<y (Event.read b))
    (hCut : ∀ a,x (Event.read a)<t↔y (Event.read a)<s)
    (S : Finset ((OfferType os)⊕(I×Address R g os L))) :
    degreeCensoredEval (degreePhysicalToken i) id (degreePhysicalCapReject J) x S [] (p3PriorityPlan fuel t cs)=
      degreeCensoredEval (degreePhysicalToken i) id (degreePhysicalCapReject J) y S [] (p3PriorityPlan fuel s cs) := by
  have hRun : (p3PriorityPlan fuel t cs).run (x∘id)=(p3PriorityPlan fuel s cs).run (y∘id) := by
    simp only [Function.comp_id]
    exact p3_priority_plan_run_comparison cs fuel x y t s hOrd hCut
  rw [degree_censored_eval_full_trace,degree_censored_eval_full_trace,hRun]
  exact if_congr (degree_cap_allowed_trace_congr (degreePhysicalToken i) x y J S [] [] rfl
    ((p3PriorityPlan fuel s cs).run (y∘id)).1) rfl rfl

def p3PlanChecked {V : Type*} [LinearOrder V]
    [DecidableEq ((OfferType os)⊕(I×Address R g os L))]
    (i : I) (cs : List (Call R g os L)) (fuel J : ℕ) (t : V)
    (S : Finset ((OfferType os)⊕(I×Address R g os L)))
    (x : Address R g os L→V) : Option Bool :=
  degreeCensoredEval (degreePhysicalToken i) id (degreePhysicalCapReject J)
    (degreeFillEntryValue t x) S [] (p3PriorityPlan fuel t cs)

set_option maxHeartbeats 950000 in
theorem p3_private_plan_grid_probability [Fintype R]
    [DecidableEq ((OfferType os)⊕(I×Address R g os L))]
    (i : I) (cs : List (Call R g os L)) (fuel J m : ℕ)
    (S : Finset ((OfferType os)⊕(I×Address R g os L)))
    (test : Option Bool→Prop) :
    |probability (gridLaw m) (fun z : Address R g os L→Fin (m+1)=>
      test (p3PlanChecked i cs fuel J (Fin.last (m+1)) S (fun o=>Fin.castSucc (z o))))-
      ((Measure.pi (fun _ : Address R g os L=>BookPrivateCavity.clockMeasure))
        {z | test (p3PlanChecked i cs fuel J (1:ℝ) S z)}).toReal| ≤
      (Fintype.card (Address R g os L):ℝ)^2/(m+1:ℝ) := by
  classical
  let : NullSingletonClass BookPrivateCavity.clockMeasure := by
    unfold BookPrivateCavity.clockMeasure
    infer_instance
  let A := Address R g os L
  let C (z : A→ℝ) := test (p3PlanChecked i cs fuel J (1:ℝ) S z)
  let P (r : GridRank A) := test (p3PlanChecked i cs fuel J (Fin.last (Fintype.card A)) S
    (fun o=>Fin.castSucc (r.symm o)))
  let G (z : A→Fin (m+1)) := test (p3PlanChecked i cs fuel J (Fin.last (m+1)) S
    (fun o=>Fin.castSucc (z o)))
  let h (z : A→ℝ) := ∀ a,z a<1
  have hGood : ∀ᵐ z ∂PriorityClockLaw.clockMeasure (I:=A) BookPrivateCavity.clockMeasure,h z :=
    (degree_unit_private_clocks_ae A).mono (fun z hz a=>(hz a).2)
  refine degree_clock_grid_to_continuous_event BookPrivateCavity.clockMeasure m G C P h hGood ?_ ?_
  · intro z r hz hCut
    have hEq := p3_private_plan_rank_congr i cs fuel J (degreeFillEntryValue (1:ℝ) z)
      (degreeFillEntryValue (Fin.last (Fintype.card A)) (fun o=>Fin.castSucc (r.symm o))) 1
      (Fin.last (Fintype.card A)) (fun a b=>by
        simpa [degreeFillEntryValue] using degree_chamber_compares_ranks r z hz a b)
      (fun a=>by simp [degreeFillEntryValue,hCut a]) S
    exact (congrArg test hEq).to_iff
  · intro z r hz
    have hEq := p3_private_plan_rank_congr i cs fuel J
      (degreeFillEntryValue (Fin.last (m+1)) (fun o=>Fin.castSucc (z o)))
      (degreeFillEntryValue (Fin.last (Fintype.card A)) (fun o=>Fin.castSucc (r.symm o)))
      (Fin.last (m+1)) (Fin.last (Fintype.card A))
      (fun a b=>by simpa [degreeFillEntryValue] using degree_chamber_compares_ranks r z hz a b)
      (fun _=>by simp [degreeFillEntryValue]) S
    exact (congrArg test hEq).to_iff

#print axioms p3_private_plan_grid_probability
end
end JSP960.TerminalDegreeAdaptive.ManySpines

