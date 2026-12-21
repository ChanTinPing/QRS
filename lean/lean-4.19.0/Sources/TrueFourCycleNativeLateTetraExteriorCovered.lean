module

public import TrueFourCycleNativeLateTetraExteriorDecode
public import TrueFourCycleNativeLateActualDeepProgram
public import TrueFourCycleNativeLateActualTetraChart
public import TrueFourCycleNativeLateScaffoldRowsProjection
@[expose] public section

/-! The actual rejected ordinary pivotal coordinate is covered by
one fixed finite chart and its decoded private suffix. Full literal
old and fresh evidence for the uniform chart price is retained. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity AnnotatedProgram Set
open JSP960.BookSingleSurvival.CompetitionCones
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B n m d : ℕ}

set_option maxHeartbeats 16000000 in
theorem actual_marked_tetra_exterior_rejection_is_covered_by_finite_chart
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban offers : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hSix : seed.card=6) (hSparse : ∀ V,(within V seed).card≤2*V.card)
    (hInitial : seen.card≤2*seed.card)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (q : ℕ) (hCap : q+q≤B) (D : ℕ)
    (hRows : ∀ e',((physicalCatalog g (trimOffers os ban).toFinset
      (fun T hT=>hinit T ((mem_trim_iff os ban T).mp (List.mem_toFinset.mp hT)).1)).offers e').card≤D)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[])
    (hSup : ∀ j,supportedFocus (r j)) (x : ScopeKeys g os B ban Bool→ℝ)
    (hX : Function.Injective x) (hq : 0<q) :
    let u : EffectiveScopedBase g os B ban := .inr (e,p)
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys (raw u) r t
    let J := Js.map (fromScopedStage seed ban x)
    let P := actualPresentation Root g os B hinit
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let V := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard (sequenceGuard good) []
    let old := (V.run x).1
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    let ch := masterScoreSelector x
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    ∀ mark, (V.run x).2=.inr mark →
    (∀ j : Fin J.length,¬RawReach J[j.val].get catalog nextCall q J[j.val].root J[j.val].cutoff) →
    (∀ j s,¬RawReach (ch s∘key) cat next q (.inl (r j)) (t j)) →
    activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0 →
    ∃ (b s : ℕ) (flag : Bool)
      (code : CappedShapeCode n seed.card b 0 1 (19+flag.toNat))
      (j : tetraExteriorAlphabet) (F : LabelledPlane PhysicalShapeNode) (M X : Finset Edge)
      (z : Option Edge) (v Y : List (OfferType (trimOffers os ban))) (l : ℕ),
      let w := addressGateWord p
      let S := exteriorChartWordSet (g:=g) (os:=os) (B:=B) seed ban F.visibleBirthList.toFinset M z e s
      let U := lateDecodedSeen seen F
      let core := F.decodedScaffold seed ∅
      let oldBan := os.toFinset.filter (fun T=>faceEdges T⊆core)
      let K := ↑(deepPrivateSlots l w.length)
      let a := canonicalDeepPrivateAddress (B:=B) ban e l w
      let pF (i : K) : ScopeKeys g os B ban Bool := (.inr (e,a i),false)
      b≤(19+flag.toNat)*(q+1) ∧ s≤q ∧ s≤w.length-(l-1) ∧
      decodeCappedShape seed seen code=some (F,M,X) ∧ X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset ∧
      tetraFixedExteriorData seed hSix ban F M j=some (e,z,v,l) ∧ M.card≤20 ∧
      S.card≤(3*D)^s ∧ Y∈S ∧ exteriorChartMark seed ban F.visibleBirthList.toFinset M z e Y=some u ∧
      within U g.toFinset=core ∧ seed⊆core ∧
      (∀ T∈os,T∈oldBan↔faceEdges T⊆core) ∧ (∀ T∈oldBan,faceEdges T⊆core) ∧
      (∃ H : Chronology P seen old,
        let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
        let hh (T : Offer) (ht : T∈os) : faceEdges T⊆g.toFinset :=
          fun f hf=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T ht)) f (mem_faceEdges.mp hf))
        let L := H.birthLog P hh hCanon hs
        retainedPhysicalBirthRows L M=F.visibleBirthList.toFinset ∧ M⊆L.ordinary ∧
        core=preplantRetainedPairs L (L.retainedBirths M) ∧
        b=(L.retainedBirths M).card ∧ L.extra=∅ ∧
        extraSnapshot P seed seen old=∅ ∧ Chronology P U old ∧ extraSnapshot P core U old=∅) ∧
      (∀ i∈(V.queryProgram.run x).1,i∈outsideSelectedPrivateCones (Rep:=Bool) ban (latePrivateEntrance e p l)) ∧
      (∀ i : K,a i∈catalog (a i).1 ∧ supportedFocus (a i).1 ∧
        (nextCall (a i)).history.back.length+q≤B) ∧
      (∀ i : K,(callStem (nextCall (a i))).length=i.val.val+1 ∧
        callStem (nextCall (a i))<+:w ∧ w.take (l+1)<+:addressGateWord (a i) ∧
        w.take (l+1)<+:callStem (nextCall (a i)) ∧
        (e,w.take (l+1))∈latePrivateEntrance e p l ∧ addressGateWord (a i)<+:w) ∧
      (∀ i : K,privateRowPass (retainedSideCatalog {w} (attachCallTag e (nextCall (a i)))) q
        (x (pF i)) (fun u=>x (taggedAttachmentScopeEmbedding ban (u,false)))) ∧
      Function.Injective pF ∧
      (∀ i j : K,i.val.val<j.val.val→x (pF j)<x (pF i)) := by
  classical
  intro u raw num Js J P good V old f ch cat next key mark hFail hRaw hRouted hNon
  have hPos : 0<seed.card := by omega
  have H := actual_marked_exterior_rejection_has_one_fixed_old_and_fresh_chart
    hinit seed seen ban offers hCanon hN hAll hBan hPos 2 hSparse hInitial phys localOrd e p
    q hCap D hRows r t hFocus hStart hSup x mark hFail hRaw hRouted hNon
  obtain ⟨l,z,b,code,F,M,X,hL,hE,hZ,_,hB,hCode,hSize,hXG,hV,hCount,⟨Y,hY,_,hMark⟩,
    ⟨H₀,hRows',hBirth,hMO,hMC,hEx⟩,⟨hWithin,hSub,hCh,hClean⟩,
    ⟨i,Z₀,Z₁,_,hSel,hW,_,hReads,hPay⟩⟩ := H
  let w := addressGateWord p
  let s := w.length-(w.take (l-1)).length
  let flag := z.isSome
  have hQ : q≤B := by omega
  have hM : M.card≤20 := by
    have hz : z.toList.length≤1 := by cases z <;> simp
    omega
  have hEq := actual_tetra_code_uses_only_two_mark_budgets z
  let code' : CappedShapeCode n seed.card b 0 1 (19+flag.toNat) := hEq ▸ code
  have hCode' : decodeCappedShape seed seen code'=some (F,M,X) := by
    cases z with
    | none => exact hCode
    | some z => exact hCode
  obtain ⟨j,hj⟩ := actual_tetra_exterior_seam_has_fixed_decoded_data seed hSix ban F M hM e hE z hZ w l hL hV
  have hC := actual_full_deep_prices_admit_fixed_unread_bank
    (fun T hT=>hinit T (List.mem_toFinset.mp hT)) ban e p q hQ hq (r 0) (hSup 0) (t 0) x hX Z₀ hSel l hPay
  have hBorn := paired_pivot_path_length_le_depth _ _ _ q _ _ _ _ _ Z₀.route
  have hSizeW : w.length ≤ q := hW ▸
    ((List.length_filterMap_le .. : (routedPrivateMembers ban Z₀.path).length≤Z₀.path.length).trans hBorn)
  have hLen : s≤w.length-(l-1) := by
    have hL' : l≤w.length := hL
    unfold s
    rw [List.length_take,min_eq_left (by omega)]
  have hOldClean : extraSnapshot P seed seen old=∅ := by
    let U := scopedCatalogueAnswerHistory catalog seed ban q Js
    have hNil : good [] := by
      simp [good,P,extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
    exact U.markerGuard_all_available_prefixes_good good x [] hNil List.prefix_rfl
  have hCore := decoded_clean_chart_scaffold_from_exact_old_rows _ M F hRows'
  refine ⟨b,s,flag,code',j,F,M,X,z,w.take (l-1),Y,l,?_,?_,hLen,hCode',hSize,hXG,hj,hM,
    hCount,hY,hMark,hWithin,hSub,?_,?_,?_,hReads,hC⟩
  · rw [←hEq]
    exact hB
  · exact (Nat.sub_le ..).trans hSizeW
  · intro T hT
    simp only [Finset.mem_filter,List.mem_toFinset.mpr hT,true_and]
  · intro T hT
    exact (Finset.mem_filter.mp hT).2
  · exact ⟨H₀,hRows'.symm,hMO,hCore,hBirth,hEx,hOldClean,hCh,hClean⟩

end
end JSP960.TrueFourCycle
