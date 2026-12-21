module

public import TrueFourCycleNativeOwnedObservable
public import TrueFourCycleAnnotatedUnreadKernel
@[expose] public section

/-! Finite cone-owned coordinate types use actual eligible triangles
and actual present resources, not a hypothetical clock at every
integer-labeled graph address. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C Rep : Type*} {g : Graph} {os : List Offer}

abbrev FiniteOwnedKey (g : Graph) (os : List Offer) (Rep : Type*) :=
  (OfferType os×Option (HostEdge g))×Rep
abbrev FinitePhysicalKey (os : List Offer) (Rep : Type*) := OfferType os×Rep

def finiteOwnedKey (core : Finset Offer) (t : OfferType os) (e : HostEdge g) (slot : Rep) :
    FiniteOwnedKey g os Rep :=
  ((t,if t.val∈core then none else some e),slot)

def finitePhysicalKey (q : FiniteOwnedKey g os Rep) : FinitePhysicalKey os Rep :=
  (q.1.1,q.2)

def finiteTimedJob (P : Presentation O C g os) (core : Finset Offer)
    (kind : O→OfferType os) (owner : O→HostEdge g) (D : ℕ) (J : OwnedTimedJob O C Rep) :
    AnnotatedProgram (FiniteOwnedKey g os Rep) ℝ (Action C O) Bool :=
  (annotatedTimed P.catalog P.next D J.root J.horizon).relabel
    (fun o => finiteOwnedKey core (kind o) (owner o) (J.slot o))

def finiteTimedHistory (P : Presentation O C g os) (core : Finset Offer)
    (kind : O→OfferType os) (owner : O→HostEdge g) (D : ℕ) :
    List (OwnedTimedJob O C Rep)→AnnotatedProgram (FiniteOwnedKey g os Rep) ℝ (Action C O) Unit
  | [] => .stop ()
  | J::Js => (finiteTimedJob P core kind owner D J).bind (fun _ => finiteTimedHistory P core kind owner D Js)

theorem finiteTimedHistory_observed_fibers {X : Type*} [MeasurableSpace X]
    [Fintype O] [Countable C] [Fintype Rep] (P : Presentation O C g os)
    (core : Finset Offer) (kind : O→OfferType os) (owner : O→HostEdge g)
    (D : ℕ) (Js : List (OwnedTimedJob O C Rep))
    (get : X→FiniteOwnedKey g os Rep→ℝ) (hGet : ∀ u,Measurable (fun x => get x u)) :
    MeasurableFibers (fun x => (finiteTimedHistory P core kind owner D Js).observedRun (get x)) := by
  induction Js with
  | nil => exact MeasurableFibers.const ([],())
  | cons J Js ih =>
    let key := fun o => finiteOwnedKey core (kind o) (owner o) (J.slot o)
    let user := fun x o => get x (key o)
    let chunk (x : X) := (finiteTimedJob P core kind owner D J).observedRun (get x)
    let after (x : X) := (finiteTimedHistory P core kind owner D Js).observedRun (get x)
    have hCore := timed_fibers user (fun o => hGet (key o)) P.catalog P.next
      D J.root (fun _=>J.horizon) measurable_const
    have hh := hCore.comp (fun e => ((e.1.map tagTimedAction).map (Sum.map id (fun p => (key p.1,p.2))),e.2))
    have hJ : MeasurableFibers chunk := by
      simpa only [chunk,finiteTimedJob,observedRun_relabel,annotatedTimed_observed,key,user,
        Function.comp_def] using hh
    have h := hJ.select (fun a x => (a.1++(after x).1,(after x).2))
      (fun a => ih.comp (fun b => (a.1++b.1,b.2)))
    simpa only [finiteTimedHistory,observedRun_bind,chunk,after,Function.comp_def] using h

def finiteClockEmbed (q : FiniteOwnedKey g os Rep) : PhysicalOwnedKey Rep :=
  ((q.1.1.val,q.1.2.map Subtype.val),q.2)

theorem finiteClockEmbed_injective :
    Function.Injective (finiteClockEmbed (g:=g) (os:=os) (Rep:=Rep)) := by
  intro a b h
  obtain ⟨⟨t,e⟩,r⟩ := a
  obtain ⟨⟨u,f⟩,s⟩ := b
  simp only [finiteClockEmbed,Prod.mk.injEq] at h ⊢
  obtain ⟨⟨ht,he⟩,hr⟩ := h
  exact ⟨⟨Subtype.ext ht,Option.map_injective Subtype.val_injective he⟩,hr⟩

theorem finiteClockEmbed_apply (core : Finset Offer) (t : OfferType os) (e : HostEdge g) (r : Rep) :
    finiteClockEmbed (finiteOwnedKey core t e r) = coreOwnedClockKey core t.val e.val r := by
  by_cases h : t.val∈core <;> simp [finiteClockEmbed,finiteOwnedKey,coreOwnedClockKey,h]

theorem finite_owned_stopped_exact_signed [Fintype O] [Countable C] [Fintype Rep] [DecidableEq Rep]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (P : Presentation O C g os) (core : Finset Offer) (kind : O→OfferType os) (owner : O→HostEdge g)
    (D : ℕ) (Js : List (OwnedTimedJob O C Rep))
    (score : List (Action C O)×(Unit⊕((FiniteOwnedKey g os Rep×Action C O)×
      (FiniteOwnedKey g os Rep×Action C O)))→ℝ) :
    let U := finiteTimedHistory P core kind owner D Js
    let S := U.stopWithMarkers finitePhysicalKey (fun _=>none)
    (∫ x : Tape (FiniteOwnedKey g os Rep) (FinitePhysicalKey os Rep) ℝ,
      score (S.run (fun q=>x (.inr (finitePhysicalKey q)))) ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x : Tape (FiniteOwnedKey g os Rep) (FinitePhysicalKey os Rep) ℝ,
        score (S.run (fun q=>x (.inl q))) ∂(PriorityClockLaw.clockMeasure μ) := by
  classical
  intro U S
  exact exact_stopped_signed_of_full_observed_fibers μ finitePhysicalKey U score
    (finiteTimedHistory_observed_fibers P core kind owner D Js _ (fun _=>measurable_pi_apply _))
    (finiteTimedHistory_observed_fibers P core kind owner D Js _ (fun _=>measurable_pi_apply _))

end
end JSP960.TrueFourCycle

