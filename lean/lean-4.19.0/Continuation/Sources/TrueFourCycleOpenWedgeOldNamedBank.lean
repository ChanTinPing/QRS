module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeOldNamedDecode
public import TrueFourCycleNativeLateOldNamedChartDecode
@[expose] public section

/-! Reindex the actual old named assay bank by the charged
gate clock. The callable addresses remain witnesses, not a part
of the fixed plan or its entropy. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B L : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

set_option maxHeartbeats 9000000 in
theorem actual_named_old_bank_is_clock_indexed_physical_parent
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hLength : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (hD : D≤B) (Js : List (ScopedStage Root g os B Rep)) (mode : Fin Js.length→Option Bool)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,(τ j).val=T)
    (hCore' : ∀ j,faceEdges (τ j).val⊆seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hRoot : ∀ j : Fin Js.length,(physicalCall Js[j.val].root).focus⊆seed ∧ Js[j.val].root.history.back=[])
    (hMode : ∀ j : Fin Js.length,
      (physicalCall Js[j.val].root).focus⊆{coneInitialPort v vs (mode j)})
    (x : ScopeKeys g os B ban Rep→ℝ)
    (hRaw : ∀ j : Fin Js.length,¬RawReach (x∘scopedStageClock seed ban Js[j.val]) catalog nextCall D
      Js[j.val].root Js[j.val].horizon)
    (assayBan : Finset Offer) (hGone : ∀ j,(τ j).val∈assayBan) (κ : ℝ)
    (hPrice : ∀ e f : HostEdge g,e≠f→∀ p : Offer,p∈os→p∉(trimOffers os assayBan).toFinset→
      e.val∈faceEdges p→f.val∈faceEdges p→∀ s∈Icc (0:ℝ) 1,
      callMass (rootCall (os:=trimOffers os assayBan) (L:=B) () {e,f}) D s≤
        (4:ℝ≥0∞)*weightENN κ s) :
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let U := scopedCatalogueAnswerHistory catalog seed ban D Js
    let G := U.stopAtMarkerGuard guard []
    let oldTrace := (G.run x).1
    let K := (G.queryProgram.run x).1
    let live := named_cone_host_ports_live hinit v vs hv τ hτ
    ∃ (old fresh : Finset (Fin L)) (phase : old→Fin Js.length) (caller : old→Call Root g os B),
      let dir (i : old) := (mode (phase i)).getD false
      let pin (i : old) : ScopeKeys g os B ban Rep := (.inl (τ i.val),Js[(phase i).val].select (τ i.val).val)
      let addr (i : old) := scopedStageClock seed ban Js[(phase i).val]
      let reset (i : old) := decodedNamedOldConeReset (os:=os) (B':=B) v vs live assayBan (dir i) i.val
      Disjoint old fresh ∧ (Finset.univ\(old∪fresh)).card≤2*(9*Js.length+2) ∧
      (∀ i,pin i∈K ∧ (physicalCall (caller i)).focus⊆seed ∧
        trimPhysicalReset assayBan B (caller i)=reset i ∧ (caller i).history.back.length<D ∧
        capturedAssayCheck catalog nextCall D (caller i) (addr i) (pin i) oldTrace (K.map (fun z=>(z,x z)))) ∧
      (∀ i j : old,i≠j→Disjoint (physicalCall (caller i)).focus (physicalCall (caller j)).focus) ∧
      (∀ i s,s∈Icc (0:ℝ) 1→callMass (reset i) D s≤(4:ℝ≥0∞)*weightENN κ s) ∧
      (∀ i j : old,phase i=phase j→ routedNamedRank (dir i) i.val< routedNamedRank (dir i) j.val→
        x (pin j)<x (pin i)) ∧
      (∀ i∈fresh,∀ rep : Rep,((Sum.inl (τ i),rep) : ScopeKeys g os B ban Rep)∉K) ∧
      (∀ i∈fresh,∀ b : Bool,∀ a∈coneIncomingCharge v vs b i,
        ∀ T∈os,a∈faceEdges T → ¬faceEdges T⊆seed →
        ∀ c o,Action.read c o∈oldTrace → (o : Address Root g os B).2.val≠T) := by
  classical
  intro P guard U G oldTrace K live
  obtain ⟨W,S,skip,pick,mark,hW,hDis,hCard,hMiss,hOne,hDist,hFresh,hRead⟩ :=
    actual_open_cone_named_paid_old_record_retains_phase_and_order hinit v vs hv hLength τ hτ seed seen
      ban D hD Js mode hCanon hAll hCore hCore' hBan hRoot hMode x hRaw
  let Z := (Finset.univ.image mark : Finset (Fin L))
  let new := Finset.univ\(W∪skip)
  have hInject : Function.Injective mark := by
    have hC : (Finset.univ.image mark).card=(Finset.univ : Finset S).card := by
      rw [Finset.card_univ,Fintype.card_coe]
      exact hCard
    intro i j he
    exact (Finset.card_image_iff.mp hC) (Finset.mem_univ i) (Finset.mem_univ j) he
  let E : S≃Z := paidNamedClockReindex S mark hInject
  let source (i : Z) := E.symm i
  have hKey (i : Z) : mark (source i)=i.val := paid_named_clock_reindex_val S mark hInject i
  let phase (i : Z) := pick (source i)
  let caller (i : Z) := Classical.choose (hOne (source i))
  let offer (i : Z) := Classical.choose (Classical.choose_spec (hOne (source i)))
  let dir (i : Z) := (mode (phase i)).getD false
  let pin (i : Z) : ScopeKeys g os B ban Rep := (.inl (τ i.val),Js[(phase i).val].select (τ i.val).val)
  let addr (i : Z) := scopedStageClock seed ban Js[(phase i).val]
  let reset (i : Z) := decodedNamedOldConeReset (os:=os) (B':=B) v vs live assayBan (dir i) i.val
  have hInfo (i : Z) :
      (offer i).2=τ i.val ∧
      (physicalCall (caller i)).parent=some (τ (source i).val).val ∧
      (physicalCall (caller i)).focus=coneIncomingCharge v vs (dir i) (source i).val ∧
      addr i (offer i)=pin i ∧ decodedOldConeParent (dir i) i.val=some (source i).val ∧
      (caller i).history.back.length<D ∧ pin i∈K ∧
      capturedAssayCheck catalog nextCall D (caller i) (addr i) (pin i) oldTrace (K.map (fun z=>(z,x z))) ∧
      (∀ j,routedNamedRank (dir i) j< routedNamedRank (dir i) i.val→
        x (pin i)<x (.inl (τ j),Js[(phase i).val].select (τ j).val)) := by
    have h := Classical.choose_spec (Classical.choose_spec (hOne (source i)))
    change _∧_∧_∧_ at h
    obtain ⟨hO,hP,hF,hA,hC,hD,hR,hPaid,hOrd⟩ := h
    have hPin : addr i (offer i)=pin i := by
      change scopedStageClock seed ban Js[(pick (source i)).val] (offer i)=_
      rw [hA]
      simp only [hKey,phase,pin]
    refine ⟨hO.trans (congrArg τ (hKey i)),hP,hF,hPin,?_,hD,?_,?_,?_⟩
    · exact (hKey i) ▸ hC
    · exact hPin ▸ hR
    · exact hPin ▸ hPaid
    · simpa only [hKey,dir,phase,pin] using hOrd
  have hPay (i : Z) := actual_old_named_chart_decodes_reset_and_price_physical_parent v vs hv τ hτ live assayBan
    (dir i) (source i).val i.val (hInfo i).2.2.2.2.1 (hGone _) (caller i)
    (hInfo i).2.1 (hInfo i).2.2.1 D κ hPrice
  refine ⟨Z,new,phase,caller,hDis,hMiss,?_,?_,fun i=> (hPay i).2,?_,hFresh,hRead⟩
  · intro i
    obtain ⟨_,_,hF,_,_,hDepth,hIn,hCheck,_⟩ := hInfo i
    refine ⟨hIn,?_,(hPay i).1,hDepth,hCheck⟩
    rw [hF]
    exact (coneIncomingCharge_subset_gate v vs hv (dir i) (τ (source i).val).val
      (source i).val (hτ _)).trans (hCore' _)
  · intro i j hne
    rw [(hInfo i).2.2.1,(hInfo j).2.2.1]
    exact hDist (source i) (source j) (fun h=>hne (E.symm.injective h))
  · intro i j hPhase hRank
    have hDir : dir i=dir j := congrArg (fun z=>(mode z).getD false) hPhase
    have h := (hInfo j).2.2.2.2.2.2.2.2 i.val (hDir ▸ hRank)
    simpa only [pin,hPhase] using h

end
end JSP960.TrueFourCycle

