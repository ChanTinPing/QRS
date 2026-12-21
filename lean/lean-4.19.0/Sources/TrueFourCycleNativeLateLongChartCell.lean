module

public import TrueFourCycleNativeLateLongOneChartMass
@[expose] public section

/-! For one decoded long chart, all chronologies are paid by
the same actual stopped record and its two kinds of fresh
coordinates. This event contains no tuning of an unread clock. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ} [Fintype Root]
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Bool) := Classical.decEq _

def actualLongFixedChartCell
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (Js : List (ScopedStage Root g os B Bool)) (mode : Fin Js.length→Option Bool)
    (core : Finset Edge) (enlarged : Finset ℕ) (assayBan : Finset Offer) (κ : ℝ)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B) (l : ℕ)
    (M : Finset Edge) (rows : Finset (ℕ×Edge)) (phaseP : M→Fin Js.length)
    (old fresh : Finset (Fin L)) (phaseN : old→Fin Js.length) (dirF : fresh→Bool)
    (select : Bool→EffectiveScopedBase g os B ban→Bool) :
    Set (ScopeKeys g os B ban Bool→ℝ) :=
    let O := ScopeKeys g os B ban Bool
    let w := addressGateWord p
    let K := ↑(deepPrivateSlots l w.length)
    let a := canonicalDeepPrivateAddress (B:=B) ban e l w
    let ww := fun a=>(decodedOldRosterWord (os:=os) seed ban rows M a).reverse
    let aa (u : M) := decodedOldRosterAttachment (os:=os) seed ban rows M e u.val
    let S := retainedInteriorRoster M ww aa
    let owner := staticInteriorOwner M ww aa
    let pos := staticInteriorPosition M ww aa
    let live := named_cone_host_ports_live hinit v vs hv τ hτ
    let dirO (j : old) := (mode (phaseN j)).getD false
    let pn (j : old) : O := (.inl (τ j.val),Js[(phaseN j).val].select (τ j.val).val)
    let pp := decodedPaidOldScope seed ban rows M e Js phaseP
    let pin := Sum.elim pn pp
    let addr := Sum.elim (fun j : old=>scopedStageClock seed ban Js[(phaseN j).val])
      (fun j : S=>scopedStageClock seed ban Js[(phaseP (owner j)).val])
    let dn (j : old) := decodedNamedOldConeReset (os:=os) (B':=B) v vs live assayBan (dirO j) j.val
    let dp := decodedPaidOldReset (os:=os) seed ban assayBan rows M e B
    let d := Sum.elim dn dp
    let ter := solePrivateTerminal ban e p
    let tag (z : fresh×Bool) := canonicalConePaidTag v vs (dirF z.1) z.1.val (live (dirF z.1) z.1.val) z.2
    let mark (j : fresh) : O := (.inl (τ j.val),select (dirF j) (.inl (τ j.val)))
    let markP (i : K) : O := (.inr (e,a i),false)
    let ports := Finset.univ.image tag
    let named := @Finset.image _ _ (Classical.decEq _)
      (fun j : fresh=>(τ j.val,select (dirF j) (.inl (τ j.val)))) Finset.univ
    let deep := latePrivateEntrance e p l
    let read := outsideSelectedNamedAndPrivateCones (B:=B) ban (singletonEntranceScope ban ports∪deep) named
    let roots := range (fun j : Fin Js.length=>Js[j.val].root)
    let Ans := CatalogTape Root g os B×(Unit⊕Action (Call Root g os B) (Address Root g os B))
    let P := actualPresentation Root g os B hinit
    let G := ((scopedTimedHistory seed ban q Js).stopAtMarkerGuard
      (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) []).readProgram
    let k := fun _ : old⊕S=>q-1
    let check := oldAssayExistCheck catalog nextCall (fun j=>k j+1) addr pin
      (fun (z : Ans)=>decodedOldCallerLegal hinit enlarged core roots assayBan d k z.1)
      (fun (z : Ans) _=>z.1)
    {x : O→ℝ | Function.Injective x ∧ (∀ j,x j∈Icc (0:ℝ) 1) ∧ Function.Injective tag ∧
      (∀ j : S,j.val.val∈assayBan) ∧ (∀ j,pin j∈read) ∧
      (∀ j u,u∈Icc (0:ℝ) 1→callMass (d j) q u≤(4:ℝ≥0∞)*weightENN κ u) ∧
      x∈stoppedScopeCell (recordCheckedProgram check [] G) read
        (fun z=>((∀ j,pin j∈z.1) ∧ z.2.2=true)) ∧
      (∀ i : K,a i∈catalog (a i).1 ∧ supportedFocus (a i).1 ∧ (nextCall (a i)).history.back.length+q≤B) ∧
      (∀ i : K,(callStem (nextCall (a i))).length=i.val.val+1 ∧
        callStem (nextCall (a i))<+:w ∧ w.take (l+1)<+:addressGateWord (a i) ∧
        w.take (l+1)<+:callStem (nextCall (a i)) ∧
        (e,w.take (l+1))∈deep ∧ addressGateWord (a i)<+:w) ∧
      (∀ j b,privateRowPass (retainedSideCatalog {ter (tag (j,b))} (rootCall (L:=B) (tag (j,b)) {tag (j,b)}))
        q (x (mark j)) (fun o=>x (taggedAttachmentScopeEmbedding ban
          (o,select (dirF j) (.inr (o.1.root,unitAddressOfTagged o)))))) ∧
      (∀ j : K,privateRowPass (retainedSideCatalog {w} (attachCallTag e (nextCall (a j))))
        q (x (markP j)) (fun o=>x (taggedAttachmentScopeEmbedding ban (o,false)))) ∧
      (∀ j k : old,phaseN j=phaseN k→ routedNamedRank (dirO j) j.val < routedNamedRank (dirO j) k.val →
        x (pn k)<x (pn j)) ∧
      (∀ j k : S,owner j=owner k→pos j < pos k→ x (pp k)<x (pp j)) ∧
      (∀ j k : fresh,dirF j=dirF k→x (mark j) < x (mark k) → routedNamedRank (dirF j) k.val < routedNamedRank (dirF j) j.val) ∧
      (∀ j k : K,j.val.val < k.val.val→ x (markP k)<x (markP j))}

end
end JSP960.TrueFourCycle
