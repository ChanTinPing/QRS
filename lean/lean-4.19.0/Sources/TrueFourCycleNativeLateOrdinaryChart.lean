module

public import TrueFourCycleNativeLateOrdinaryOrder
public import TrueFourCycleNativeLateFixedOldProgram
@[expose] public section

/-! Complete simultaneous price for one fixed ordinary exterior
chart, including all possible phase choices and chronological
interleavings. The certificate uses the literal stopped
trace, and a fresh bank priced on its complement. -/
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
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
variable [Fintype Root]
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Bool) := Classical.decEq _

set_option maxHeartbeats 24000000 in
theorem matched_ordinary_exterior_chart_mass
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (Js : List (ScopedStage Root g os B Bool))
    (hB : 0<B) (hCap : q+q≤B) (hq : 0<q) (hJs : 0<Js.length)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] ∧ J.root.parent=none)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (core : Finset Edge) (enlarged : Finset ℕ) (hEnlarged : within enlarged g.toFinset=core)
    (hSub : seed⊆core)
    (oldBan : Finset Offer) (hOldBan : ∀ T∈os,T∈oldBan↔faceEdges T⊆core)
    (hInternal : ∀ T∈oldBan,faceEdges T⊆core)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B) (l : ℕ)
    (rows : Finset (ℕ×Edge)) (M : Finset Edge) (κ : ℝ) (hκ : 1024≤κ)
    (hPrice : ∀ u v : HostEdge g,u≠v→∀ p : Offer,p∉(trimOffers os oldBan).toFinset→
      u.val∈faceEdges p→v.val∈faceEdges p→∀ s∈Icc (0:ℝ) 1,
      callMass (rootCall (os:=trimOffers os oldBan) (L:=B) () {u,v}) q s≤
        (4:ℝ≥0∞)*weightENN κ s)
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark κ s)
    (hS : ∀ (e : HostEdge g) (s : ℝ),s∈Icc (0:ℝ) 1 →
      (callMass (rootCall (os:=trimOffers os ban) (L:=B) e {e}) (q+1) s).toReal≤2*benchmark κ s) :
    let O := ScopeKeys g os B ban Bool
    let w := addressGateWord p
    let K := ↑(deepPrivateSlots l w.length)
    let a := canonicalDeepPrivateAddress (B:=B) ban e l w
    let read := outsideSelectedPrivateCones (Rep:=Bool) ban (latePrivateEntrance e p l)
    let w₀ := fun a=>(decodedOldRosterWord (os:=os) seed ban rows M a).reverse
    let tag (z : M) := decodedOldRosterAttachment (os:=os) seed ban rows M e z.val
    let A := retainedInteriorRoster M w₀ tag
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let U := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard guard []
    let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
    let hh (T : Offer) (ht : T∈os) : faceEdges T⊆g.toFinset :=
      fun f hf=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T ht)) f (mem_faceEdges.mp hf))
    let pF (i : K) : O := (.inr (e,a i),false)
    ∀ event : Set (O→ℝ),
    (∀ x∈event,Function.Injective x ∧ (∀ j,x j∈Icc (0:ℝ) 1) ∧
      (∀ j : Fin Js.length,¬RawReach (x∘scopedStageClock seed ban Js[j.val]) catalog nextCall q
        Js[j.val].root Js[j.val].horizon) ∧
      (let old := (U.run x).1
       ∃ H : Chronology P seen old,
        let L := H.birthLog P hh hCanon hs
        retainedPhysicalBirthRows L M=rows ∧ M⊆L.ordinary ∧
        core=preplantRetainedPairs L (L.retainedBirths M) ∧
        extraSnapshot P seed seen old=∅ ∧ Chronology P enlarged old ∧
        extraSnapshot P core enlarged old=∅) ∧
      (∀ i∈(U.queryProgram.run x).1,i∈read) ∧
      (∀ i : K,a i∈catalog (a i).1 ∧ supportedFocus (a i).1 ∧
        (nextCall (a i)).history.back.length+q≤B) ∧
      (∀ i : K,(callStem (nextCall (a i))).length=i.val.val+1 ∧
        callStem (nextCall (a i))<+:w ∧ w.take (l+1)<+:addressGateWord (a i) ∧
        w.take (l+1)<+:callStem (nextCall (a i)) ∧
        (e,w.take (l+1))∈latePrivateEntrance e p l ∧ addressGateWord (a i)<+:w) ∧
      (∀ i : K,privateRowPass (retainedSideCatalog {w} (attachCallTag e (nextCall (a i)))) q
        (x (pF i)) (fun u=>x (taggedAttachmentScopeEmbedding ban (u,false)))) ∧
      Function.Injective pF ∧
      (∀ i j : K,i.val.val<j.val.val→x (pF j)<x (pF i))) →
    let d := A.card+Fintype.card K
    (PriorityClockLaw.clockMeasure clockMeasure) event ≤
      ((Js.length : ℝ≥0∞)^M.card)*(((M.card : ℝ≥0∞)+1)^d*
        (((4:ℝ≥0∞)^A.card*(16:ℝ≥0∞)^Fintype.card K)*
          ((ENNReal.ofReal (paidWindowMass κ 1))^d * (d.factorial : ℝ≥0∞)⁻¹))) := by
  classical
  intro O w K a read w₀ tag A P guard U hs hh pF event hEvent d
  let owner := staticInteriorOwner M w₀ tag
  let pos := staticInteriorPosition M w₀ tag
  let dA : ↑A→Call Unit g (trimOffers os oldBan) B :=
    decodedPaidOldReset (os:=os) seed ban oldBan rows M e B
  let Phase := ↑M→Fin Js.length
  let pin (phase : Phase) := decodedPaidOldScope seed ban rows M e Js phase
  let pick (phase : Phase) := fun j : A=>Js[(phase (owner j)).val].select
  let addr (phase : Phase) := fun j : A=>scopedStageClock seed ban Js[(phase (owner j)).val]
  let roots := range (fun j : Fin Js.length=>Js[j.val].root)
  let Ans := CatalogTape Root g os B×(Unit⊕Action (Call Root g os B) (Address Root g os B))
  let G := ((scopedTimedHistory seed ban q Js).stopAtMarkerGuard guard []).readProgram
  let check (phase : Phase) :=
    oldAssayExistCheck catalog nextCall (fun _ : ↑A=>q) (addr phase) (pin phase)
      (fun (z : Ans)=>decodedOldCallerLegal hinit enlarged core roots oldBan dA (fun _=>q-1) z.1)
      (fun (z : Ans) _=>z.1)
  let F (phase : Phase) := {x ∈ event |
    (∀ j,pin phase j∈read ∧ j.val.val∈oldBan) ∧
    (∀ j,∀ s∈Icc (0:ℝ) 1,callMass (dA j) q s≤(4:ℝ≥0∞)*weightENN κ s) ∧
    (∀ j j' : ↑A,owner j=owner j'→pos j<pos j'→x (pin phase j')<x (pin phase j)) ∧
    x∈stoppedScopeCell (recordCheckedProgram (check phase) [] G) read
        (fun z=>(∀ j,pin phase j∈z.1) ∧ z.2.2=true)}
  have hCover (x) (hx : x∈event) : ∃ phase,x∈F phase := by
    obtain ⟨_,_,hRaw,⟨H,hRows,hM,hCore,hClean,hEn,hZero⟩,hRead,_,_,_,_,_⟩ := hEvent x hx
    have hBan' (T : Offer) (hT : T∈os) : T∈oldBan↔
        faceEdges T⊆preplantRetainedPairs (H.birthLog P hh hCanon hs)
          ((H.birthLog P hh hCanon hs).retainedBirths M) := by
      rw [hOldBan T hT,←hCore]
    obtain ⟨phase,_,hPin,_,hPay,hOrder,hCheck⟩ := actual_stopped_decoded_old_program_passes
      hinit seed seen ban q hCap hB Js hJs hRoot hCanon hAll hBan x hRaw
      rows M e oldBan enlarged core read κ hPrice H hClean hRows hM hBan' hCore hEn hZero hRead
    exact ⟨phase,hx,(fun j=>(hPin j).2),hPay,hOrder,hCheck⟩
  let μ := PriorityClockLaw.clockMeasure (I:=O) clockMeasure
  let C (phase : Phase) (x : O→ℝ) := x∘Sum.elim (pin phase) pF
  have hR (j j' : ↑A) (hOwn : owner j=owner j') (hPos : pos j=pos j') : j=j' := by
    have h1 := (static_interior_owner_position M w₀ tag j).2.2
    have h2 := (static_interior_owner_position M w₀ tag j').2.2
    change (w₀ (owner j).val).reverse[pos j]?=some j.val at h1
    rw [hOwn,hPos] at h1
    exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
  have hKey (phase : Phase) : Function.Injective (pin phase) := by
    intro a b h
    let f := decodedPaidOldPhysicalKeys seed ban rows M e Js phase
    apply f.injective
    change f a=f b
    rw [←decoded_old_pins_match_fixed_physical_embedding seed ban rows M e Js phase a,
      ←decoded_old_pins_match_fixed_physical_embedding seed ban rows M e Js phase b]
    exact congrArg (scopedReplayClockPhysical ban) h
  have hK : Function.Injective (fun i : K=>i.val.val) := fun _ _ h=>Subtype.ext (Fin.ext h)
  have hSeparate (x) (hx : x∈event) (i : K) : pF i∉read := by
    have hGeom := (hEvent x hx).2.2.2.2.2.2.1 i
    have hNe := private_key_outside_old_scope_if_reserved_entrance_prefix ban
      (latePrivateEntrance e p l) ∅ (attachAddressTag e (a i)) false (w.take (l+1))
      hGeom.2.2.2.2.1 hGeom.2.2.1
    change ((.inr (e,unitAddressOfTagged (attachAddressTag e (a i))),false) : O)∉_ at hNe
    rw [tag_unitAddress_exact] at hNe
    simpa [outsideSelectedNamedAndPrivateCones,namedScopesAsPhysicalReadKeys,read] using hNe
  have hInj (phase : Phase) (x) (hx : x∈F phase) : Function.Injective (C phase x) := by
    intro i j hij
    have hKeyEq := (hEvent x hx.1).1 hij
    change Sum.elim (pin phase) pF i=Sum.elim (pin phase) pF j at hKeyEq
    cases i <;> cases j
    · exact congrArg Sum.inl (hKey phase hKeyEq)
    · rename_i i j
      change pin phase i=pF j at hKeyEq
      exact (hSeparate x hx.1 j (hKeyEq ▸ (hx.2.1 i).1)).elim
    · rename_i i j
      change pF i=pin phase j at hKeyEq
      exact (hSeparate x hx.1 i (hKeyEq.symm ▸ (hx.2.1 j).1)).elim
    · exact congrArg Sum.inr ((hEvent x hx.1).2.2.2.2.2.2.2.2.1 hKeyEq)
  have hQ : q≤B := by omega
  have hFuel : q-1+1=q := by omega
  let bnd := ((4:ℝ≥0∞)^A.card*(16:ℝ≥0∞)^Fintype.card K)*
    ((ENNReal.ofReal (paidWindowMass κ 1))^d * (d.factorial : ℝ≥0∞)⁻¹)
  have hSum := fixed_clock_bank_descending_order_union μ event F hCover C owner pos
    (fun i : K=>i.val.val) hR hK hInj
    (fun phase x hx i j h1 h2=>hx.2.2.2.1 i j h1 h2)
    (fun phase x hx i j h=> (hEvent x hx.1).2.2.2.2.2.2.2.2.2 i j h) bnd
    (by
      intro phase ord
      by_cases hF : (F phase).Nonempty
      · obtain ⟨x₀,hx₀⟩ := hF
        have hD := hEvent x₀ hx₀.1
        let oldKey := decodedPaidOldPhysicalKeys seed ban rows M e Js phase
        let dummy := freeBoolReplicaOfAny oldKey
          (decoded_old_pins_are_injective_on_raw_type seed ban rows M e Js phase) (thinType ban p.2)
        have hCell :=
          fixed_ordinary_exterior_chamber_payment hinit seed seen ban q Js hB hQ
            (fun j hj=>(hRoot j hj).1) (fun j hj=>(hRoot j hj).2) hCanon hAll hBan core enlarged roots
            hEnlarged (fun c hc=>by obtain ⟨j,rfl⟩:=hc; exact (hRoot _ (List.getElem_mem j.isLt)).1.trans hSub)
            oldBan hOldBan hInternal e p l ord (pin phase) oldKey
            (decoded_old_pins_match_fixed_physical_embedding seed ban rows M e Js phase)
            (fun j=>(hx₀.2.1 j).2) dummy (pick phase) (addr phase)
            (fun j o=>predictableScopedReplayClock_physical seed ban o (pick phase j o.2.val))
            dA (fun _=>q-1) κ hκ (fun j t ht=>by simpa only [hFuel] using hx₀.2.2.1 j t ht)
            hw hC hS (fun j=>(hx₀.2.1 j).1) hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.1
            (F phase∩{y | StrictMono (C phase y∘ord.symm)})
        have hRes := hCell (by
          intro x hx
          have hE := hEvent x hx.1.1
          exact ⟨by simpa only [hFuel] using hx.1.2.2.2.2,hx.2,fun _=>hE.2.1 _,
            hE.2.2.2.2.2.2.2.1⟩)
        simpa only [bnd,d,A,K,Fintype.card_coe] using hRes
      · have hE : F phase∩{y | StrictMono (C phase y∘ord.symm)}=∅ := by
          rw [Set.not_nonempty_iff_eq_empty.mp hF,Set.empty_inter]
        rw [hE,measure_empty]
        exact zero_le _)
  have hPhase : Fintype.card Phase=Js.length^M.card := decoded_old_phase_plan_count M Js.length
  simpa only [bnd,d,Fintype.card_coe,hPhase,Nat.cast_pow] using hSum

end
end JSP960.TrueFourCycle
