module

public import TerminalDegreePrivateAbortCover
public import TerminalDegreeScannerTraceRank
public import TerminalDegreePrivateClockGridTransfer
public import BookPrivateCavityStrictTape
@[expose] public section

/-! Both censored answer and uncensored answer depend only on the
relative ordering of real reads. Clock values returned at synthetic
entry checkpoints are irrelevant even to an abort. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset MeasureTheory Set CriticalQuery CriticalQuery.Predictable
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookSingleSurvival Catalog Visits
open JSP960.BookPrivateCavity
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O K V W : Type*} [LinearOrder V] [LinearOrder W] [DecidableEq K]

omit [LinearOrder V] [LinearOrder W] in
theorem degree_cap_reject_ignores_values
    (J : ℕ) (a : List (Event O×V)) (b : List (Event O×W)) (h : a.map Prod.fst=b.map Prod.fst)
    (o : Event O) : degreePhysicalCapReject J a o=degreePhysicalCapReject J b o := by
  cases o with
  | read x => rfl
  | enter x =>
    unfold degreePhysicalCapReject
    have ha : a.countP (degreeEntryBit ∘ Prod.fst)=(a.map Prod.fst).countP degreeEntryBit :=
      List.countP_map.symm
    have hb : b.countP (degreeEntryBit ∘ Prod.fst)=(b.map Prod.fst).countP degreeEntryBit :=
      List.countP_map.symm
    rw [ha,hb,h]

omit [LinearOrder V] [LinearOrder W] in
theorem degree_cap_allowed_trace_congr
    (physical : Event O→K) (x : Event O→V) (y : Event O→W) (J : ℕ)
    (S : Finset K) (a : List (Event O×V)) (b : List (Event O×W))
    (h : a.map Prod.fst=b.map Prod.fst) (tr : List (Event O)) :
    degreeAllowedTrace physical id (degreePhysicalCapReject J) x S a tr ↔
      degreeAllowedTrace physical id (degreePhysicalCapReject J) y S b tr := by
  induction tr generalizing S a b with
  | nil => rfl
  | cons o os ih =>
    simp only [degreeAllowedTrace,degree_cap_reject_ignores_values J a b h o]
    have hc : ((o,x (id o))::a).map Prod.fst=((o,y (id o))::b).map Prod.fst := by simpa
    exact and_congr_right' (ih (insert (physical o) S) _ _ hc)

variable {I : Type*} {g : Graph} {os : List Offer} {L : ℕ}

def degreePriorityScout [LinearOrder V] (c : Call Unit g os L) (fuel : ℕ) (t : V) :
    Program (Event (Address Unit g os L)) V Bool :=
  degreeInstrumentedScanner (fun o=>catalog (nextCall o)) fuel t (catalog c)

theorem degree_actual_private_scout_comparison
    [DecidableEq ((OfferType os)⊕(I×Address Unit g os L))]
    (i : I) (c : Call Unit g os L) (fuel J : ℕ)
    (x : Event (Address Unit g os L)→V) (y : Event (Address Unit g os L)→W)
    (t : V) (s : W)
    (hOrd : ∀ a b,x (Event.read a)<x (Event.read b)↔y (Event.read a)<y (Event.read b))
    (hCut : ∀ a,x (Event.read a)<t↔y (Event.read a)<s)
    (S : Finset ((OfferType os)⊕(I×Address Unit g os L))) :
    degreeCensoredEval (degreePhysicalToken i) id (degreePhysicalCapReject J) x S []
      (degreePriorityScout c fuel t)=
      degreeCensoredEval (degreePhysicalToken i) id (degreePhysicalCapReject J) y S []
        (degreePriorityScout c fuel s) := by
  classical
  have hRun : (degreePriorityScout c fuel t).run (x∘id)=(degreePriorityScout c fuel s).run (y∘id) := by
    simp only [Function.comp_id,degreePriorityScout,degree_instrumented_scanner_run]
    exact canonical_degree_visits_comparison c (fun o=>x (Event.read o)) (fun o=>y (Event.read o))
      hOrd fuel t s hCut
  rw [degree_censored_eval_full_trace,degree_censored_eval_full_trace,hRun]
  have hh := degree_cap_allowed_trace_congr (degreePhysicalToken i) x y J S [] [] rfl
    ((degreePriorityScout c fuel s).run (y∘id)).1
  exact if_congr hh rfl rfl

#print axioms degree_actual_private_scout_comparison
end
end JSP960.TerminalDegreeAdaptive
