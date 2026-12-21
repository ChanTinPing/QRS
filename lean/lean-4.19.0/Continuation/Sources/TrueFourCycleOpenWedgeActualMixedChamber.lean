module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeMixedPaidCell
public import TrueFourCycleNativeLateCheckedScopeAdmission
@[expose] public section

/-! Joint old-and-fresh pricing for a fixed decoded chronological
chamber. The old restriction is the read-only assay program,
not a separate conditioning on its probability of succeeding.
The old density and fresh disjoint-bank calculation act on
one measure, so there is no independence assumption on the old
named and ordinary parts or on the event selecting the chart. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalTerminalLaw JSP960.BookJointSurvival.FirstRead
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.CompetitionCones
open JSP960.BookSingleSurvival.CompetitionConditioning
open AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep J K : Type*} {g : Graph} {os : List Offer} {B B' m : ℕ}
variable [Fintype Root] [Fintype Rep] [Fintype J] [Fintype K]
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

set_option maxHeartbeats 9500000 in
theorem actual_decoded_old_and_new_chronological_chamber_mass_at_tags
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (D : ℕ) (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (hLen : 0<B)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none)
    (hCap : ∀ J∈Js,D+J.root.history.back.length≤B)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (preplant : Finset Edge) (enlargedSeen : Finset ℕ)
    (roots : Set (Call Root g os B))
    (hEnlarged : within enlargedSeen g.toFinset=preplant)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆preplant)
    (assayBan : Finset Offer) (hAssay : ∀ T∈os,T∈assayBan↔faceEdges T⊆preplant)
    (hAssayInternal : ∀ T∈assayBan,faceEdges T⊆preplant)
    (read : Finset (ScopeKeys g os B ban Rep))
    (accept : List (ScopeKeys g os B ban Rep) ×
      (CatalogTape Root g os B×(Unit⊕Action (Call Root g os B) (Address Root g os B)))→Prop)
    (old : Finset (Fin m))
    (pin : old→ScopeKeys g os B ban Rep) (hPin : ∀ j,pin j∈read)
    (oldKey : old↪RealKeys os Rep)
    (hKey : ∀ j,scopedReplayClockPhysical ban (pin j)=oldKey j)
    (hKeyGone : ∀ j,(oldKey j).1.val∈assayBan)
    (dummy : freeIndices oldKey)
    (pick : old→Offer→Rep)
    (addr : old→Address Root g os B→ScopeKeys g os B ban Rep)
    (hAddr : ∀ j a,scopedReplayClockPhysical ban (addr j a)=(a.2,pick j a.2.val))
    (d : old→Call Unit g (trimOffers os assayBan) B') (k : old→ℕ)
    (κ : ℝ) (hκ : 1024≤κ) (β : ℝ≥0∞)
    (hPrice : ∀ j,∀ t∈Icc (0:ℝ) 1,callMass (d j) (k j+1) t≤β*weightENN κ t)
    (slot : (J⊕K)≃{j : Fin m // j∉old})
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (tag : J×Bool→HostEdge g) (e : HostEdge g)
    (a : K→Address Unit g (trimOffers os ban) B)
    (hA : ∀ i,a i∈catalog (a i).1 ∧ supportedFocus (a i).1)
    (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (q : ℕ) (hQ : q≤B) (hK : ∀ i,(nextCall (a i)).history.back.length+q≤B)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark κ s)
    (hS : ∀ (j : J) (b : Bool) (s : ℝ),s∈Icc (0:ℝ) 1 →
      (callMass (rootCall (os:=trimOffers os ban) (L:=B) (tag (j,b)) {tag (j,b)})
        (q+1) s).toReal≤2*benchmark κ s) :
    let O := ScopeKeys g os B ban Rep
    let Ans := CatalogTape Root g os B×(Unit⊕Action (Call Root g os B) (Address Root g os B))
    let check := oldAssayExistCheck catalog nextCall (fun j=>k j+1) addr pin
      (fun (z : Ans)=>decodedOldCallerLegal hinit enlargedSeen preplant roots assayBan d k z.1)
      (fun (z : Ans) _=>z.1)
    let P := actualPresentation Root g os B hinit
    let G₀ := ((scopedTimedHistory seed ban D Js).stopAtMarkerGuard
      (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) []).readProgram
    let G := recordCheckedProgram check [] G₀
    let pass := fun z=>(accept (z.1,z.2.1) ∧ (∀ j,pin j∈z.1)) ∧ z.2.2=true
    let c := initialFreshRows ban tag e a
    let row := fun j=>retainedSideCatalog {ter (c j).root} (c j)
    let I := Σ j : ((J×Bool)⊕K),{z // z∈row j}
    let a (i : I) := i.2.val
    let src : ((J×Bool)⊕K)→J⊕K := Sum.elim (fun z=>.inl z.1) Sum.inr
    let L := {o : O // o∈read}→ℝ
    let N := {o : O // o∉read}→ℝ
    let P₁ := {j : Fin m // j∉old}
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : O=>ℝ) (fun o=>o∈read)
    let R := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m=>ℝ) (fun j=>j∈old)
    let oldPin (x : L) (j : old) := x ⟨pin j,hPin j⟩
    ∀ (key : P₁⊕(Σ i : I,{z // z∈Cone (a i)})↪{o : O // o∉read}),
    let ν := PriorityClockLaw.clockMeasure clockMeasure
    let pin (z : L×N) (p : P₁) := z.2 (key (.inl p))
    let E := {z : L×N | (StrictMono (R.symm (oldPin z.1,pin z)) ∧
      (∀ j,R.symm (oldPin z.1,pin z) j∈Icc (0:ℝ) 1)) ∧
      ∀ i : I,(fun u : {z // z∈Cone (a i)}=>z.2 (key (.inr ⟨i,u⟩)))∈
        freshCandidateConeMass (a i) q (pin z (slot (src i.1)))}
    Measure.map split (ν.restrict (stoppedScopeCell G read pass)) E ≤
      (β^old.card*(16:ℝ≥0∞)^Fintype.card (J⊕K)) *
        ((ENNReal.ofReal (paidWindowMass κ 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  intro O Ans check P G₀ G pass c row I a' src L N P₁ split R oldPin key ν fresh E
  have hCheck (A : List O) (z : Ans) :
      MeasurableSet {x : O→ℝ | check (A.map (fun p=>(p,x p))) z=true} :=
    measurable_old_assay_exist_check catalog nextCall _ addr pin _ _ A z
  obtain ⟨hG₀,_,_⟩ := actual_geometry_stop_fibers_and_clean_raw_owner hinit seed seen ban D Js
    hLen hRoot hWord hCap hCanon hAll hBan
  have hG : MeasurableFibers (G.run : (O→ℝ)→_) :=
    recordCheckedProgram_measurable_fibers check id G₀ hG₀ hCheck
  have hMap := actual_decoded_roster_checked_old_density hinit seed seen ban D Js hLen
    hRoot hWord hCap hCanon hAll hBan preplant enlargedSeen roots hEnlarged hRoots assayBan hAssay
    hAssayInternal read accept pin hPin oldKey hKey hKeyGone dummy pick addr hAddr d k κ β hPrice
  have hMeas : Measurable oldPin := by
    apply measurable_pi_lambda
    intro j
    exact measurable_pi_apply (⟨pin j,hPin j⟩ : {o : O // o∈read})
  have hF := actual_stopped_mixed_named_private_paid_cell_bound_at_tags ban old slot G hG read pass hw
    tag e a hA ter q hQ hK κ hκ (β^old.card) hC hS key oldPin hMeas
  apply hF
  simpa only [Fintype.card_coe] using hMap

end
end JSP960.TrueFourCycle

