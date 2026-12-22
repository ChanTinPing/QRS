module

public import TerminalDegreeActualInternalMass
public import TerminalDegreeActualOldMass
public import TerminalDegreeCleanOldWitness
@[expose] public section

/-! Four disjointly chargeable explanations for abort of the literal
private scanner: old initial neighbor, too many real visits, first
internal extra, or an entered ancestry touching an old label. No
independence is assumed for the frozen physical history. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Set JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout
open CanonicalDefect Chronological SeedOrigin ActualSpines LongBin RegisteredSupport VisitUnique TapeSupport
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {I : Type*} {g : Graph} {os : List Offer} {L : ℕ}

def degreePrivateScout (c : Call Unit g os L) (fuel : ℕ) (t : ℝ) :
    Program (Event (Address Unit g os L)) ℝ Bool :=
  degreeInstrumentedScanner (fun o=>catalog (nextCall o)) fuel t (catalog c)

set_option maxHeartbeats 1050000 in
theorem degree_private_abort_has_actual_witness
    [DecidableEq ((OfferType os)⊕(I×Address Unit g os L))]
    (hi : ∀ T∈os,Eligible g T) (i : I)
    (focus : Finset (HostEdge g)) (c : Call Unit g os L) (hc : c=rootCall () focus)
    (fuel J u x : ℕ) (hF : fuel≤L+1) (hux : u≠x) (he : edge u x∈g.toFinset)
    (hFocus : (physicalCall c).focus={edge u x})
    (S : Finset ((OfferType os)⊕(I×Address Unit g os L))) (H : Finset ℕ)
    (hDummy : ∀ o,Sum.inr (i,o)∉S)
    (hSeen : ∀ T : OfferType os,Sum.inl T∈S→faceVerts T.val⊆H)
    (z : Event (Address Unit g os L)→ℝ) (hBox : ∀ o,z (Event.read o)∈Icc (0:ℝ) 1)
    (hAbort : degreeCensoredEval (degreePhysicalToken i) id (degreePhysicalCapReject J)
      z S [] (degreePrivateScout c fuel 1)=none) :
    let get := fun o=>z (Event.read o)
    x∈H ∨ J<(canonicalVisits c fuel 1 get).1.countP degreeEntryBit ∨
      get∈degreeActualInternalBad hi c fuel J u x ∨
      ∃ w∈H,get∈degreeActualOldMarkEvent c {u,x} fuel J w := by
  classical
  dsimp only
  let get : Address Unit g os L→ℝ := fun o=>z (Event.read o)
  let tr := (canonicalVisits c fuel 1 get).1
  by_cases hX : x∈H
  · exact Or.inl hX
  apply Or.inr
  by_cases hCap : J<tr.countP degreeEntryBit
  · exact Or.inl hCap
  apply Or.inr
  have hJ := Nat.le_of_not_gt hCap
  have hRoot : (physicalCall c).parent=none := by subst c; rfl
  have hReg : Regular (physicalCall c) := Or.inl ⟨hRoot,by simp [hFocus]⟩
  have hFuel : fuel+c.history.back.length≤L+1 := by
    rw [hc]
    change fuel ≤ L + 1
    exact hF
  have hN : tr.Nodup := canonicalVisits_nodup c fuel 1 get hFuel
  have hRun : ((degreePrivateScout c fuel 1).run z).1=tr := by
    unfold degreePrivateScout
    rw [degree_instrumented_scanner_run]
    rfl
  rcases degree_single_edge_actual_clean_or_extra hi c u x hux he hRoot hFocus fuel 1 get hFuel with hClean|hExtra
  · obtain ⟨Q,hO⟩:=hClean
    apply Or.inr
    have hFreshKeys : (tr.map (degreePhysicalToken i)).Nodup := by
      have leg : ∀ e ∈ tr, Legal e.address := event_catalog_regular hi c hReg fuel 1 get
      have hv : ((lift tr leg).map erase).Nodup := by
        rw [erase_lift]
        exact hN
      have h := degree_clean_raw_tokens_nodup i hi c (lift tr leg) hv Q
      rw [erase_lift] at h
      exact h
    have hOld : ∃ o∈tr,degreePhysicalToken i o∈S := by
      have hAll := degree_censored_cap_abort_cover (degreePhysicalToken i) id z S J
        (degreePrivateScout c fuel 1) hAbort
      rw [Function.comp_id,hRun] at hAll
      exact (hAll.resolve_left (not_not.mpr hFreshKeys)).resolve_right hCap
    obtain ⟨o,ho,hOld⟩:=hOld
    cases o with
    | enter a => exact (hDummy a hOld).elim
    | read a =>
      have hA : DegreeFocusAway c H := by
        intro e he
        rw [hFocus] at he
        obtain rfl:=mem_singleton.mp he
        rcases le_total u x with hh|hh
        · exact Or.inr (by simpa [edge_of_le hh] using hX)
        · exact Or.inl (by simpa [edge_comm u x,edge_of_le hh] using hX)
      have hSeedRank (E : Enrollment) (huv : edge u x∈E.seed) (v : ℕ) (hv : v∈({u,x}:Finset ℕ)) :
          E.rank v=0 := by
        have hh := E.seedInitial _ huv
        rcases (show v=u∨v=x from by simpa using hv) with hv'|hv'
        · rw [hv']
          rcases le_total u x with hu|hu
          · simpa only [edge_of_le hu] using hh.1
          · simpa only [edge_comm u x,edge_of_le hu] using hh.2
        · rw [hv']
          rcases le_total u x with hu|hu
          · simpa only [edge_of_le hu] using hh.2
          · simpa only [edge_comm u x,edge_of_le hu] using hh.1
      have hU (v : ℕ) (hv : v∈({u,x}:Finset ℕ)) : Q.state.data.rank v=0 :=
        hSeedRank Q.state.data (by rw [hO.1]; simp) v hv
      obtain ⟨w,p,born,hW,_,hD,_,_,hP,hBorn,hFresh,hLast⟩:=degree_clean_old_read_true_path
        hi c fuel J 1 get _ Q hN hJ hReg {u,x} H hU hA a ho (hSeen a.2 hOld)
      refine ⟨w,hW,hBox,p.length,hD,p,?_,hP⟩
      exact (degree_old_word_roster_spec ..).mpr
        ⟨actual_route get fuel c 1 p hP,get,born,hP,hBorn,hFresh,hLast⟩
  · obtain ⟨p,q,s,hs,G,hO⟩:=hExtra
    exact Or.inl ⟨hBox,hJ,p,q,s,hs,G,hO⟩

#print axioms degree_private_abort_has_actual_witness
end
end JSP960.TerminalDegreeAdaptive
