module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleNativeLateChamberOrderReindex
public import TrueFourCycleNativeLateLongFreshScope
public import TrueFourCycleOpenWedgeActualMixedChamber
@[expose] public section

/-! Simultaneous old and fresh payment on an actual chart of
an arbitrary named cone. The read reservation is allowed to
depend on the decoded plan, never on the values of untested
coordinates within that chamber. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.FirstRead JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.CompetitionCones
open JSP960.BookSingleSurvival.CompetitionConditioning
open AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root A J K : Type*} {g : Graph} {os : List Offer} {B m : ℕ}
variable [Fintype Root] [Fintype A] [Fintype J] [Fintype K]
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Bool) := Classical.decEq _

set_option maxHeartbeats 19000000 in
theorem fixed_long_mixed_exterior_chamber_payment_at_tags
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (Js : List (ScopedStage Root g os B Bool))
    (hB : 0<B) (hQ : q≤B)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (core : Finset Edge) (enlarged : Finset ℕ) (roots : Set (Call Root g os B))
    (hEnlarged : within enlarged g.toFinset=core)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆core)
    (oldBan : Finset Offer) (hOldBan : ∀ T∈os,T∈oldBan↔faceEdges T⊆core)
    (hInternal : ∀ T∈oldBan,faceEdges T⊆core)
    (ord : A⊕(J⊕K) ≃ Fin m)
    (pin : A→ScopeKeys g os B ban Bool)
    (oldKey : A↪RealKeys os Bool) (hKey : ∀ j,scopedReplayClockPhysical ban (pin j)=oldKey j)
    (hGone : ∀ j,(oldKey j).1.val∈oldBan)
    (dummy : freeIndices oldKey) (pick : A→Offer→Bool)
    (addr : A→Address Root g os B→ScopeKeys g os B ban Bool)
    (hAddr : ∀ j a,scopedReplayClockPhysical ban (addr j a)=(a.2,pick j a.2.val))
    (d : A→Call Unit g (trimOffers os oldBan) B) (k : A→ℕ)
    (κ : ℝ) (hκ : 1024≤κ)
    (hPrice : ∀ j,∀ t∈Icc (0:ℝ) 1,callMass (d j) (k j+1) t≤(4:ℝ≥0∞)*weightENN κ t)
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark κ s)
    (tag : J×Bool→HostEdge g) (hTag : Function.Injective tag)
    (hS : ∀ (j : J) (b : Bool) (s : ℝ),s∈Icc (0:ℝ) 1 →
      (callMass (rootCall (os:=trimOffers os ban) (L:=B) (tag (j,b)) {tag (j,b)})
        (q+1) s).toReal≤2*benchmark κ s)
    (e : HostEdge g) (a : K→Address Unit g (trimOffers os ban) B)
    (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (hPos : ∀ k,0<(callStem (nextCall (a k))).length)
    (hDepth : Function.Injective (fun k=>(callStem (nextCall (a k))).length))
    (hTer : ∀ k,callStem (nextCall (a k))<+:ter e)
    (ports : Finset (HostEdge g)) (hPorts : ∀ j,tag j∈ports)
    (deep : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (hDeep : ∀ k,∃ v,(e,v)∈deep ∧ v<+:callStem (nextCall (a k)))
    (named : Finset (OfferType os×Bool))
    (fpin : J⊕K↪EffectiveScopedBase g os B ban) (rPin : J⊕K→Bool)
    (hNamed : ∀ p f,fpin p=.inl f → (f,rPin p)∈named)
    (hPrivate : ∀ p f b,fpin p=.inr (f,b) → addressGateWord b<+:ter f ∧
      ∃ v,(f,v)∈deep ∧ v<+:addressGateWord b)
    (rSide : ((J×Bool)⊕K)→Address (HostEdge g) g (trimOffers os ban) B→Bool)
    (hCats : ∀ i : K,a i∈catalog (a i).1 ∧ supportedFocus (a i).1 ∧
      (nextCall (a i)).history.back.length+q≤B) :
    let O := ScopeKeys g os B ban Bool
    let read := outsideSelectedNamedAndPrivateCones (B:=B) ban (singletonEntranceScope ban ports∪deep) named
    let Ans := CatalogTape Root g os B×(Unit⊕Action (Call Root g os B) (Address Root g os B))
    let P := actualPresentation Root g os B hinit
    let G := ((scopedTimedHistory seed ban q Js).stopAtMarkerGuard
      (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) []).readProgram
    let check := oldAssayExistCheck catalog nextCall (fun j=>k j+1) addr pin
      (fun (z : Ans)=>decodedOldCallerLegal hinit enlarged core roots oldBan d k z.1)
      (fun (z : Ans) _=>z.1)
    let pF (i : J⊕K) : O := (fpin i,rPin i)
    let clocks (x : O→ℝ) := (x∘Sum.elim pin pF)∘ord.symm
    let c := initialFreshRows ban tag e a
    let row := fun j=>retainedSideCatalog {ter (c j).root} (c j)
    let src : (J×Bool)⊕K→J⊕K := Sum.elim (fun z=>.inl z.1) Sum.inr
    (∀ j,pin j∈read) →
    ∀ event : Set (O→ℝ),
    (∀ x∈event,
      x∈stoppedScopeCell (recordCheckedProgram check [] G) read
        (fun z=>(∀ j,pin j∈z.1) ∧ z.2.2=true) ∧
      StrictMono (clocks x) ∧ (∀ j,clocks x j∈Icc (0:ℝ) 1) ∧
      ∀ i,privateRowPass (row i) q (x (pF (src i)))
        (fun u=>x (taggedAttachmentScopeEmbedding ban (u,rSide i u)))) →
    (PriorityClockLaw.clockMeasure clockMeasure) event ≤
      ((4:ℝ≥0∞)^Fintype.card A*(16:ℝ≥0∞)^Fintype.card (J⊕K))*
        ((ENNReal.ofReal (paidWindowMass κ 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  intro O read Ans P G check pF clocks c row src hPin event hEvent
  let old := oldSlotsOfOrder ord
  let eA := (oldPaymentEquiv ord).symm
  let eF := (freshPaymentEquiv ord).symm
  let slot := freshPaymentEquiv ord
  let I := Σ j : (J×Bool)⊕K,{u // u∈row j}
  let P₁ := {j : Fin m // j∉old}
  let ν := PriorityClockLaw.clockMeasure (I:=O) clockMeasure
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : O=>ℝ) (fun o=>o∈read)
  let S := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m=>ℝ) (fun j=>j∈old)
  let X₀ := {o : O // o∈read}→ℝ
  let X₁ := {o : O // o∉read}→ℝ
  let oldPin : X₀→(↑old)→ℝ := fun x j=>x ⟨pin (eA j),hPin (eA j)⟩
  let keyA : old↪RealKeys os Bool := eA.toEmbedding.trans oldKey
  let dummyA : freeIndices keyA := ⟨dummy.val,fun h=>by
    obtain ⟨j,hj⟩ := h
    exact dummy.property ⟨eA j,hj⟩⟩
  have hCap (J) (hJ : J∈Js) : q+J.root.history.back.length≤B := by
    rw [(hWord J hJ).1,List.length_nil,Nat.add_zero]
    exact hQ
  obtain ⟨key,hF,hA⟩ := stopped_full_named_ports_and_deep_private_arm_build_one_unread_bank ban
    tag hTag e a ter hPos hDepth hTer ports hPorts deep hDeep named
    (eF.toEmbedding.trans fpin) (rPin∘eF) (fun p f hf=>hNamed (eF p) f hf)
    (fun p f v hf=>hPrivate (eF p) f v hf) rSide
  let fresh (z : X₀×X₁) (j : P₁) := z.2 (key (.inl j))
  let pay := {z : X₀×X₁ | (StrictMono (S.symm (oldPin z.1,fresh z)) ∧
    (∀ j,S.symm (oldPin z.1,fresh z) j∈Icc (0:ℝ) 1)) ∧
    ∀ i : I,(fun u : {z // z∈Cone i.2.val}=>z.2 (key (.inr ⟨i,u⟩)))∈
      freshCandidateConeMass i.2.val q (fresh z (slot (src i.1)))}
  let checkA := oldAssayExistCheck catalog nextCall (fun j=>k (eA j)+1) (addr∘eA) (pin∘eA)
    (fun (z : Ans)=>decodedOldCallerLegal hinit enlarged core roots oldBan (d∘eA) (k∘eA) z.1)
    (fun (z : Ans) _=>z.1)
  let C := stoppedScopeCell (recordCheckedProgram checkA [] G) read
    (fun z=>(True ∧ (∀ j,(pin∘eA) j∈z.1)) ∧ z.2.2=true)
  have hBound := actual_decoded_old_and_new_chronological_chamber_mass_at_tags
    (J:=J) (K:=K) hinit seed seen ban q Js hB hRoot hWord hCap hCanon hAll hBan
    core enlarged roots hEnlarged hRoots oldBan hOldBan hInternal read (fun _=>True)
    old (pin∘eA) (fun j=>hPin (eA j)) keyA (fun j=>hKey (eA j))
    (fun j=>hGone (eA j)) dummyA (pick∘eA) (addr∘eA) (fun j z=>hAddr (eA j) z)
    (d∘eA) (k∘eA) κ hκ 4 (fun j=>hPrice (eA j)) slot hw tag e a
    (fun j=>⟨(hCats j).1,(hCats j).2.1⟩) ter q hQ (fun j=>(hCats j).2.2)
    hC hS key
  have hBound' : Measure.map split (ν.restrict C) pay≤_ := hBound
  rw [oldSlotsOfOrder_card ord] at hBound'
  apply le_trans ?_ hBound'
  have hMeas : MeasurableSet pay :=
    measurable_paid_chamber_of_bank read old (fun i : I=>i.2.val) (fun _=>q) oldPin
      (measurable_pi_lambda _ (fun _=>measurable_pi_apply _)) key (fun i=>slot (src i.1)) id
  apply event_le_restricted_split_measure ν split event C pay hMeas
  intro x hx
  obtain ⟨hOld,hTime,hUnit,hRows⟩ := hEvent x hx
  have hPA (j : P₁) : (key (.inl j)).val=pF (eF j) := hF j
  have hTime' : S.symm (oldPin (split x).1,x∘(pF∘eF))=clocks x :=
    ordered_mixed_slot_values_are_the_original_clock_order ord pin pF x
  refine ⟨?_,?_⟩
  · have hAcheck : checkA=check :=
        actual_fixed_old_check_reindexes_exactly eA hinit enlarged core roots oldBan d k O addr pin
    unfold C
    rw [hAcheck]
    exact (checked_read_scope_accept_iff G check read
      (fun z=>True ∧ ∀ j,(pin∘eA) j∈z.1) x).mpr
      (by
        obtain ⟨⟨h1,h2⟩,h3⟩ := (checked_read_scope_accept_iff G check read
          (fun z=>∀ j,pin j∈z.1) x).mp hOld
        exact ⟨⟨h1,trivial,fun j=>h2 (eA j)⟩,h3⟩)
  · exact actual_paid_rows_admit_the_mixed_chamber_event ban old read row
      (fun _=>q) (slot∘src) (by
        intro j u hu
        rw [(catalog_mem.mp (retainedSideCatalog_subset _ _ hu)).1]
        cases hj : j with
        | inl t => simp [c,hj,initialFreshRows,rootCall,History.empty,hQ]
        | inr t => simpa [c,hj,initialFreshRows,attachCallTag] using (hCats t).2.2)
      oldPin (pF∘eF) (fun i u=>taggedAttachmentScopeEmbedding ban (u,rSide i u))
      x key hPA (by intro i u; exact hA i u)
      (hTime' ▸ hTime) (hTime' ▸ hUnit) (by
        intro j
        simpa [eF,slot,Function.comp_def] using hRows j)

end
end JSP960.TrueFourCycle

