module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleNativeLateLongFreshMixedDecoder
public import TrueFourCycleNativeLateLongAllChamberPrices
public import TrueFourCycleOpenWedgeLongMixedChamber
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

set_option maxHeartbeats 29000000 in
theorem one_fixed_actual_long_chart_mass_at_tags
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hL : 0<L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (hCap : q+q≤B) (hq : 0<q)
    (Js : List (ScopedStage Root g os B Bool)) (hLen : Js.length=6) (mode : Fin Js.length→Option Bool)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] ∧ J.root.parent=none)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (core : Finset Edge) (enlarged : Finset ℕ) (hEnlarged : within enlarged g.toFinset=core)
    (hSub : seed⊆core)
    (assayBan : Finset Offer) (hAB : ∀ T∈os,T∈assayBan↔faceEdges T⊆core)
    (hABI : ∀ T∈assayBan,faceEdges T⊆core) (hN : ∀ j,faceEdges (τ j).val⊆seed)
    (κ : ℝ) (hκ : 1024≤κ)
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark κ s)
    (hS : ∀ (j : Fin L) (dir b : Bool) (u : ℝ),u∈Icc (0:ℝ) 1 →
      let live := named_cone_host_ports_live hinit v vs hv τ hτ
      let f := canonicalConePaidTag v vs dir j (live dir j) b
      (callMass (rootCall (os:=trimOffers os ban) (L:=B) f {f}) (q+1) u).toReal≤2*benchmark κ u)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B) (l : ℕ)
    (M : Finset Edge) (hM : M.card≤20) (rows : Finset (ℕ×Edge))
    (phaseP : M→Fin Js.length)
    (old fresh : Finset (Fin L)) (phaseN : old→Fin Js.length) (dirF : fresh→Bool)
    (select : Bool→EffectiveScopedBase g os B ban→Bool) :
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
    let m := Fintype.card ((old⊕S)⊕(fresh⊕K))
    ∀ event : Set (O→ℝ),
    (∀ x∈event,Function.Injective x ∧ (∀ j,x j∈Icc (0:ℝ) 1) ∧ Function.Injective tag ∧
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
      (∀ j k : K,j.val.val < k.val.val→ x (markP k)<x (markP j))) →
    ((PriorityClockLaw.clockMeasure clockMeasure) event).toReal≤
      (464:ℝ)^m*(paidWindowMass κ 1)^m/(m.factorial:ℝ) := by
  classical
  intro O w K a ww aa S owner pos live dirO pn pp pin addr dn dp d ter tag mark markP
    ports named deep read roots Ans P G k check m event hEvent
  let pick := Sum.elim (fun j : old=>Js[(phaseN j).val].select)
    (fun j : S=>Js[(phaseP (owner j)).val].select)
  let site := Sum.elim mark markP
  have hα := (paid_window_small_on_unit hκ (by norm_num : (1:ℝ)∈Icc 0 1)).1
  by_cases ne : event.Nonempty
  · obtain ⟨y,hy⟩ := ne
    obtain ⟨_,_,hTag,hPgone,hPin,hPrice,_,hCats,hShape,hNR,hPR,_,_,_,_⟩ := hEvent y hy
    have hI (j : Fin L) : (τ j).val∈ban :=
      (hBan _ (List.mem_toFinset.mp (τ j).property)).mpr (hN j)
    have hII (j : Fin L) : (τ j).val∈assayBan :=
      (hAB _ (List.mem_toFinset.mp (τ j).property)).mpr ((hN j).trans hSub)
    obtain ⟨key,hKey,hGone,⟨dummy⟩,hPinI,hAddr⟩ := actual_mixed_long_fixed_old_pin_embedding v vs hv hL τ hτ
      old Js phaseN seed ban assayBan hI hII rows M e phaseP hPgone
    obtain ⟨fpin,hSite,hSiteI,hNamed,hPrivate,hDeep,hPos,hDepth,hTer,_⟩ :=
      actual_long_fresh_mixed_rows_admit_one_decoded_bank v vs hv τ hτ fresh dirF (fun j=>live (dirF j) j.val)
        ban q y e p l select hShape hNR hPR
    let rPin := Prod.snd∘site
    let c := initialFreshRows ban tag e a
    let row := fun j=>retainedSideCatalog {ter (c j).root} (c j)
    let src : (fresh×Bool)⊕K→fresh⊕K := Sum.elim (fun z=>.inl z.1) Sum.inr
    let rSide : ((fresh×Bool)⊕K)→Address (HostEdge g) g (trimOffers os ban) B→Bool :=
      Sum.elim (fun z o=>select (dirF z.1) (.inr (o.1.root,unitAddressOfTagged o))) (fun _ _=>false)
    let clock (x : O→ℝ) := x∘Sum.elim pin site
    have hPorts (j : fresh×Bool) : tag j∈ports := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨reserved,hReserved,_⟩ := stopped_full_named_ports_and_deep_private_arm_build_one_unread_bank ban
      tag hTag e a ter hPos hDepth hTer ports hPorts deep hDeep named fpin rPin hNamed hPrivate rSide
    have hNot (j : fresh⊕K) : site j∉read := by
      have he : (reserved (.inl j)).val=site j := (hReserved j).trans (hSite j)
      exact he ▸ (reserved (.inl j)).property
    have hSep := old_and_fresh_logical_clock_lists_are_jointly_injective read pin site hPinI hSiteI hPin hNot
    have hRoots : ∀ r∈roots,(physicalCall r).focus⊆core := by
      rintro _ ⟨j,rfl⟩
      exact ((hRoot _ (List.getElem_mem j.isLt)).1).trans hSub
    have hB : 0<B := by omega
    have hQ : q≤B := by omega
    have hFuel : q-1+1=q := by omega
    let ix := Fintype.equivFin ((old⊕S)⊕(fresh⊕K))
    have hOdir (i j : old) (h : Fin.cast hLen (phaseN i)=Fin.cast hLen (phaseN j)) :
        dirO i=dirO j := congrArg (fun z=>(mode z).getD false) ((finCongr hLen).injective h)
    refine fixed_long_chart_mass_all_chronological_orders ix (by simpa only [Fintype.card_coe] using hM)
      (fun j=>Fin.cast hLen (phaseN j)) owner dirF
      (fun j=>routedNamedRank (dirO j) j.val) pos
      (fun j=>routedNamedRank (dirF j) j.val) (fun j=>j.val.val)
      (fun i j h he=>by
        change routedNamedRank (dirO i) i.val=routedNamedRank (dirO j) j.val at he
        rw [hOdir i j h] at he
        exact Subtype.ext (routedNamedRank_injective (dirO j) he))
      (static_old_owner_and_position_are_together_injective ban M ww aa)
      (fun i j h he=>by
        change routedNamedRank (dirF i) i.val=routedNamedRank (dirF j) j.val at he
        rw [h] at he
        exact Subtype.ext (routedNamedRank_injective (dirF j) he))
      (fun _ _ h=>Subtype.ext (Fin.ext h)) _ event clock
      (fun x hx=>(hEvent x hx).1.comp hSep) ?_ ?_ ?_ ?_ _ hα ?_
    · intro x hx i j ph rank
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hA,_,_,_⟩ := hEvent x hx
      have hr := hOdir i j ph
      change routedNamedRank (dirO i) i.val < routedNamedRank (dirO j) j.val at rank
      rw [←hr] at rank
      exact hA i j ((finCongr hLen).injective ph) rank
    · intro x hx i j own rank
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hJ,_,_⟩ := hEvent x hx
      exact hJ i j own rank
    · intro x hx i j di hr
      obtain ⟨hX,_,_,_,_,_,_,_,_,_,_,_,_,hN,_⟩ := hEvent x hx
      have hs : Function.Injective (fun j : fresh=>mark j) :=
        fun _ _ h=> Sum.inl.inj (hSiteI (show site (.inl _)=site (.inl _) from h))
      change routedNamedRank (dirF i) i.val < routedNamedRank (dirF j) j.val at hr
      rcases lt_trichotomy (x (mark j)) (x (mark i)) with h|h|h
      · exact h
      · have he := hs (hX h)
        exact (lt_irrefl _ (he ▸ hr)).elim
      · have hh := hN i j di h
        rw [←di] at hr
        exact (lt_asymm hh hr).elim
    · intro x hx i j hr
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hK⟩ := hEvent x hx
      exact hK i j hr
    · intro ord
      apply fixed_long_mixed_exterior_chamber_payment_at_tags hinit seed seen ban q Js hB hQ
        (fun J hJ=>(hRoot J hJ).1) (fun J hJ=>(hRoot J hJ).2) hCanon hAll hBan
        core enlarged roots hEnlarged hRoots assayBan hAB hABI ord pin key hKey hGone dummy pick addr hAddr
        d k κ hκ (by simpa only [k,hFuel] using hPrice) hw hC tag hTag (fun j b u hu=>hS j.val (dirF j) b u hu) e a ter hPos hDepth hTer
        ports hPorts deep hDeep named fpin rPin hNamed hPrivate rSide hCats hPin
      intro x hx
      obtain ⟨_,hUnit,_,_,_,_,hOld,_,_,hNR,hPR,_,_,_,_⟩ := hEvent x hx.1
      have hs : (fun j=>(fpin j,rPin j))=site := funext hSite
      refine ⟨hOld,?_,fun j=>hUnit _,?_⟩
      · change StrictMono ((x∘Sum.elim pin (fun i=>(fpin i,rPin i)))∘ord.symm)
        rw [hs]
        exact hx.2
      · rintro (j|j)
        · change privateRowPass (retainedSideCatalog {ter (tag j)} (rootCall (L:=B) (tag j) {tag j}))
            q (x (fpin (.inl j.1),rPin (.inl j.1)))
            (fun o=>x (taggedAttachmentScopeEmbedding ban (o,select (dirF j.1) (.inr (o.1.root,unitAddressOfTagged o)))))
          rw [hSite (.inl j.1)]
          exact hNR j.1 j.2
        · change privateRowPass (retainedSideCatalog {ter e} (attachCallTag e (nextCall (a j))))
            q (x (fpin (.inr j),rPin (.inr j)))
            (fun o=>x (taggedAttachmentScopeEmbedding ban (o,false)))
          have hEq : ter e=w := by simp [ter,solePrivateTerminal,w]
          rw [hSite (.inr j),hEq]
          exact hPR j
  · rw [Set.not_nonempty_iff_eq_empty.mp ne,measure_empty,ENNReal.toReal_zero]
    positivity

end
end JSP960.TrueFourCycle

