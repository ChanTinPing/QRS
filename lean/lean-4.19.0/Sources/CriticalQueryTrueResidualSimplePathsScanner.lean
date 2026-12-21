module

public import CriticalQueryTrueResidualSimplePathsOldMass
public import CriticalQueryTrueResidualSimplePathsThreeRootPlan
public import TerminalDegreePrivateAbortCover
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits CanonicalDefect Chronological SeedOrigin RegisteredSupport
open SeedAndAncestors ScaffoldClosure PriorCompetition Eager VisitUnique BirthLedger OwnerLedger TapeSupport
open scoped Classical List
noncomputable section
universe u
variable {R : Type u} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

def p3InstrumentedPlan (fuel : ℕ) :
    List (Call R g os L×ℝ)→Program (Event (Address R g os L)) ℝ Bool
  | [] => .stop true
  | (c,t)::rest =>
    bind (degreeInstrumentedScanner (fun o=>catalog (nextCall o)) fuel t (catalog c))
      (fun x=>bind (p3InstrumentedPlan fuel rest) (fun y=>.stop (x && y)))

theorem p3_instrumented_plan_trace (plan : List (Call R g os L×ℝ)) (fuel : ℕ)
    (z : Event (Address R g os L)→ℝ) :
    ((p3InstrumentedPlan fuel plan).run z).1=trialsTrace plan fuel (fun o=>z (.read o)) := by
  induction plan with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨c,t⟩:=a
    simp only [p3InstrumentedPlan,run_bind,Program.run,List.append_nil,trialsTrace,List.flatMap_cons]
    rw [degree_instrumented_scanner_run]
    change (canonicalVisits c fuel t (fun o=>z (.read o))).1++_ = _
    apply congrArg ((canonicalVisits c fuel t (fun o=>z (.read o))).1 ++ ·)
    exact ih

theorem p3_instrumented_plan_value (plan : List (Call R g os L×ℝ)) (fuel : ℕ)
    (z : Event (Address R g os L)→ℝ) :
    ((p3InstrumentedPlan fuel plan).run z).2=
      plan.all (fun q=>(canonicalVisits q.1 fuel q.2 (fun o=>z (.read o))).2) := by
  induction plan with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨c,t⟩:=a
    simp only [p3InstrumentedPlan,run_bind,Program.run,List.all_cons]
    rw [degree_instrumented_scanner_run,ih]
    rfl


/-- The entire real plan, not each row in isolation, admits one clean
physical snapshot or its genuine first extra relative to the same seed. -/
theorem p3_plan_clean_or_extra
    (hi : ∀ T∈os,Eligible g T) (plan : List (Call R g os L×ℝ)) (fuel : ℕ)
    (get : Address R g os L→ℝ)
    (hReg : ∀ q∈plan,Regular (physicalCall q.1))
    (hCap : ∀ q∈plan,fuel+q.1.history.back.length≤L+1)
    (hRoots : plan.Pairwise (fun a b=>a.1.root≠b.1.root))
    (seed : Finset Edge) (known : Finset ℕ)
    (hCanon : ∀ e∈seed,e.1<e.2) (hKnown : ∀ e∈seed,e.1∈known ∧ e.2∈known)
    (hSeed : seed⊆g.toFinset) (hTF : ∀ t : Offer,¬faceEdges t⊆seed)
    (hNoExtra : ∀ x∈known,∀ y∈known,x≠y → edge x y∈g.toFinset → edge x y∈seed)
    (owner : Edge→Call R g os L)
    (hOwn : ∀ q∈plan,∀ e∈(physicalCall q.1).focus,e∈seed ∧ owner e=q.1) :
    let roots := fun c=>∃ t,(c,t)∈plan
    let tr := trialsTrace plan fuel get
    let legal := trials_trace_legal plan fuel get hi hReg
    (∃ S : Snapshot (spec hi roots) (lift tr legal).reverse, Origin seed known S.state) ∨
    ∃ (pre post : List (Event (Op R g os L))) (o : Op R g os L),
      tr=pre.map CanonicalDefect.erase++Event.enter o.1::post.map CanonicalDefect.erase ∧
      ∃ G : ExtraAt (spec hi roots) pre.reverse o,Origin seed known G.before.state := by
  classical
  dsimp only
  let roots := fun c=>∃ t,(c,t)∈plan
  let A := spec hi roots
  let tr := trialsTrace plan fuel get
  let legal := trials_trace_legal plan fuel get hi hReg
  let S := initialState seed known hCanon hKnown
  have hAgree : HostAgreement A.H S := by
    intro a ha b hb hab
    exact ⟨hNoExtra a ha b hb hab,fun h=>hSeed h⟩
  let T : Snapshot A [] := {
    state := S
    owners := initialOwners A.toTapeView hCanon hKnown owner
    agreement := hAgree
    triangleFree := hTF
    active := by
      intro c e hE H
      rcases H with Hr|Hp
      · obtain ⟨t,ht⟩:=Hr
        exact hOwn (c,t) ht _ hE
      · simp at Hp
    reads := by simp
  }
  have hInit : Origin seed known T.state := ⟨rfl,by intro x hx _; exact hx⟩
  have hs : RawSupport roots tr := trials_trace_support plan fuel get hi hReg hCap
  have hN : (lift tr legal).Nodup := List.Nodup.of_map CanonicalDefect.erase (by
    rw [erase_lift]; exact trials_trace_nodup plan fuel get hCap hRoots)
  rcases degree_tracked_suffix A (lift tr legal) (supported_lift roots tr legal hi hs) hN
      (lift tr legal) [] rfl T hInit with hh|hh
  · exact Or.inl hh
  · obtain ⟨pre,o,post,hh,G,hG⟩:=hh
    have he := congrArg (List.map CanonicalDefect.erase) hh
    rw [erase_lift,List.map_append,List.map_cons] at he
    exact Or.inr ⟨pre,post,o,he,G,hG⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines

