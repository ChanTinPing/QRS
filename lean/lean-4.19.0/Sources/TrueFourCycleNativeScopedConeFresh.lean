module

public import TrueFourCycleNativeAncestorGateRead
public import TrueFourCycleNativeGeometryLateScopeKernel
@[expose] public section

/-! Admission at a *deep* word cone within an attachment. An older
stage may have explored other branches at the same attachment. It
cannot have read any of the retained cone's coordinates, in any
replica, if the cone's entrance word did not appear in its transcript. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory Set AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

theorem predictable_scoped_private_read_unpacks
    (seed : Finset Edge) (ban : Finset Offer)
    (o : Address R g os B) (r : Rep) (e : HostEdge g)
    (a : Address Unit g (trimOffers os ban) B)
    (h : (predictableScopedReplayClock seed ban o r).1=Sum.inr (e,a)) :
    ∃ ho : o.2.val∉ban,logicalSeedPort seed ban o=some e ∧ logicalPrivateAddress ban e o ho=a := by
  classical
  by_cases ho : o.2.val∈ban
  · simp [predictableScopedReplayClock,ho] at h
  · cases hc : logicalSeedPort seed ban o with
    | none => simp [predictableScopedReplayClock,ho,hc] at h
    | some f =>
      simp only [predictableScopedReplayClock,dite_eq_right ho,hc,Sum.inr.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨ho,rfl,rfl⟩

theorem old_scoped_program_deep_cone_entrance_was_read {A : Type*}
    (seed : Finset Edge) (ban : Finset Offer)
    (roots : Set (Call R g os B))
    (P : AnnotatedProgram (ScopeKeys g os B ban Rep) ℝ (Action (Call R g os B) (Address R g os B)) A)
    (hAsk : AllAsks (isScopedCatalogRead seed ban) P) (x : ScopeKeys g os B ban Rep→ℝ)
    (hCausal : Causal nextCall (roots,∅) (P.run x).1)
    (hRoot : ∀ c∈roots,c.history.back=[])
    (hRead : ∀ d p,Action.read d p∈(P.run x).1 → p.1=d)
    (hCap : ∀ c o,Action.invoke c o∈(P.run x).1 → c.history.back.length<B)
    (e : HostEdge g) (a : Address Unit g (trimOffers os ban) B) (r : Rep)
    (hQ : (Sum.inr (e,a),r)∈(P.readProgram.run x).1)
    (w : List (OfferType (trimOffers os ban))) (hw : w≠[])
    (hW : w<+:addressGateWord a) :
    OldPrivateReadWord seed ban e (P.run x).1 w := by
  obtain ⟨ev,hEv,hCat⟩ := hAsk.has_event_of_read x hQ
  obtain ⟨c,o,hOC,rfl,hEQ⟩ := hCat
  have hS : (predictableScopedReplayClock seed ban o r).1=Sum.inr (e,a) :=
    (congrArg Prod.fst hEQ).symm
  obtain ⟨ho,hPort,ha⟩ := predictable_scoped_private_read_unpacks seed ban o r e a hS
  exact private_history_prefix_was_read_in_same_attachment seed ban roots (P.run x).1
    hCausal hRoot hRead hCap c o hEv ho e hPort w hw (ha.symm ▸ hW)

def outsideSelectedPrivateCones [Fintype Rep] (ban : Finset Offer)
    (late : Set (HostEdge g×List (OfferType (trimOffers os ban)))) :
    Finset (ScopeKeys g os B ban Rep) := by
  classical
  exact Finset.univ.filter (fun q => match q.1 with
    | .inl _ => True
    | .inr (e,a) => ∀ w,(e,w)∈late→¬w<+:addressGateWord a)

set_option maxHeartbeats 2300000 in
theorem actual_stopped_geometry_admits_deep_private_cones [Fintype Rep]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call R g os B) Rep))
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[])
    (hCap : ∀ J∈Js,D+J.root.history.back.length≤B)
    (hAll : within seen g.toFinset=seed)
    (x : ScopeKeys g os B ban Rep→ℝ)
    (late : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (hNE : ∀ e w,(e,w)∈late→w≠[]) :
    let P := actualPresentation R g os B hinit
    let U := scopedTimedHistory seed ban D Js
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let G := U.stopAtMarkerGuard (sequenceGuard good) []
    (∀ e w,(e,w)∈late→¬OldPrivateReadWord seed ban e (G.run x).1 w) →
      ∀ q∈(G.readProgram.run x).1,q∈outsideSelectedPrivateCones ban late := by
  classical
  intro P U good G hNo q hQ
  let ys := (G.run x).1
  let J := Js.map (fromScopedStage seed ban x)
  let roots : Set (Call R g os B) := {c | ∃ j∈J,j.root=c}
  have hMapped (j : MixedJob (Address R g os B) (Call R g os B) ℝ) (hj : j∈J) :
      (physicalCall j.root).focus⊆seed ∧ j.root.history.back=[] ∧ D+j.root.history.back.length≤B := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
    exact ⟨hRoot u hu,hWord u hu,hCap u hu⟩
  have hRoots : ∀ c∈roots,c.history.back=[] := by
    rintro c ⟨j,hj,rfl⟩
    exact (hMapped j hj).2.1
  have hSeen (j : MixedJob (Address R g os B) (Call R g os B) ℝ) (hj : j∈J) :
      coversFocus seen (P.data j.root).focus := by
    intro a ha
    have hA : a∈within seen g.toFinset := hAll.symm ▸ (hMapped j hj).1 ha
    exact (Finset.mem_filter.mp hA).2
  have hPre : ys<+:mixedTrace P D J :=
    (scopedTimedHistory_run_is_actual_mixed hinit seed ban D Js x) ▸
      U.markerGuard_run_is_prefix (sequenceGuard good) x []
  have hCopy := hPre
  obtain ⟨tail,ht⟩ := hCopy
  have hC := (ht ▸ mixedTrace_chronology P D J seen hSeen).prefix P
  have hCa := (ht ▸ mixedTrace_causal P D J (roots,∅) (fun j hj=>⟨j,hj,rfl⟩)).prefix
  have hRead (c : Call R g os B) (o : Address R g os B) (hm : Action.read c o∈ys) :
      o.1=c := (catalog_mem.mp (hC.read_focus_known_at_end P hm).1).1
  obtain ⟨hMem,hPartPre,_,_⟩ := actual_mixed_prefix_cut_blocks P D J hPre seen
    (fun j=>hSeen _ (List.getElem_mem j.isLt))
  have hDepth (c : Call R g os B) (o : Address R g os B) (hm : Action.invoke c o∈ys) :
      c.history.back.length<B := by
    obtain ⟨i,hi⟩ := (hMem _).mp hm
    have hiData := hMapped _ (List.getElem_mem i.isLt)
    exact actual_timed_invoked_caller_within_history_capacity J[i.val].get D J[i.val].root J[i.val].cutoff
      hiData.2.2 ((hPartPre i).subset hi)
  have hAsks : AllAsks (isScopedCatalogRead seed ban) G :=
    (scopedTimedHistory_allAsks seed ban D Js).markerGuard (sequenceGuard good) []
  rcases q with ⟨q,r⟩
  cases q with
  | inl u => simp [outsideSelectedPrivateCones]
  | inr z =>
    obtain ⟨e,a⟩ := z
    simp only [outsideSelectedPrivateCones,Finset.mem_filter,Finset.mem_univ,true_and]
    intro w hw hp
    exact hNo e w hw (old_scoped_program_deep_cone_entrance_was_read seed ban roots G hAsks x
      hCa hRoots hRead hDepth e a r hQ w (hNE _ _ hw) hp)

set_option maxHeartbeats 2100000 in
theorem deep_private_cone_fixed_cell_product_kernel [Fintype R] [Fintype Rep]
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call R g os B) Rep))
    (guard : List (Action (Call R g os B) (Address R g os B)) →
      Action (Call R g os B) (Address R g os B)→Bool)
    (late : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (accept : List (Action (Call R g os B) (Address R g os B))×
      (Unit⊕Action (Call R g os B) (Address R g os B))→Prop) :
    let P := ((scopedTimedHistory seed ban D Js).stopAtMarkerGuard guard []).readProgram
    let r := outsideSelectedPrivateCones (os:=os) (B:=B) (Rep:=Rep) ban late
    let read := fun q=>q∈r
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ScopeKeys g os B ban Rep=>ℝ) read
    ((PriorityClockLaw.clockMeasure clockMeasure).restrict (stoppedScopeCell P r (fun z=>accept z.2))).map split =
      ((Measure.pi (fun _ : {q : ScopeKeys g os B ban Rep // read q}=>clockMeasure)).restrict
        (stoppedScopeLocal P r (fun z=>accept z.2))).prod
        (Measure.pi (fun _ : {q : ScopeKeys g os B ban Rep // ¬read q}=>clockMeasure)) := by
  classical
  intro P r read split
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let U := scopedTimedHistory seed ban D Js
  have hRun : MeasurableFibers (P.run : (ScopeKeys g os B ban Rep→ℝ)→_) :=
    (U.stopAtMarkerGuard guard []).readProgram_measurable_from_observed (fun x=>x)
      (marker_guard_preserves_fibers guard _ [] U
        (scopedTimedHistory_observable seed ban D Js (fun x=>x) (fun q=>measurable_pi_apply q)))
  exact stopped_program_product_kernel P r (fun z=>accept z.2) hRun clockMeasure

end
end JSP960.TrueFourCycle

