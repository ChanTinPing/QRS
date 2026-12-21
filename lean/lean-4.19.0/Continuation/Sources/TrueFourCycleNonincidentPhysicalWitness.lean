module

public import TrueFourCycleNonincidentActualOldCap
public import TrueFourCycleNonincidentNativeRecorded
public import TrueFourCycleNonincidentCanonicalSupport
public import TrueFourCycleForwardDedupMerge
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem forward_tip_in_root_or_word (z : Offer) (A : List Offer) :
    forwardTip z A∈z::A := by
  induction A generalizing z with
  | nil => simp [forwardTip]
  | cons T ts ih =>
      exact List.mem_cons_of_mem _ (ih T)

theorem all_left_pool_has_link_chain (offers : Finset Offer)
    (p : Offer×Offer) (A : List Offer)
    (h : A.map (Prod.mk ForwardArm.left)∈
      forwardWordChoices offers (A.map (Prod.mk ForwardArm.left)).length p) :
    forwardOrdinaryLinks p.1 A := by
  induction A generalizing p with
  | nil => trivial
  | cons T A ih =>
      obtain ⟨hStep,hTail⟩ := (forwardWordChoices_cons offers
        (A.map (Prod.mk ForwardArm.left)).length p (.left,T) (A.map (Prod.mk .left))).mp h
      exact ⟨(mem_forwardStepChoices offers p .left T).mp hStep |>.2,
        ih (forwardUpdatePair p (.left,T)) hTail⟩

/-- For an actual localized cutoff discrepancy on the ideal padded tape,
the good low alternative supplies a canonical finite code, its literal
support on the realized host, and the extra-edge exponent. -/
theorem actual_nonincident_cutoff_physical_witness
    {g : Graph} {os : List Offer} {m : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (ho : os.Nodup)
    (label : Fin m≃OfferType os) (i : Fin m) (r : OfferType os×Bool→ℝ)
    (B k n : ℕ) (s : ℝ) (hs : s≤2) (hGate : nativeTerminalClockGate k r)
    (e f : HostEdge g) (hGood : f.val∉forwardBadPartner os.toFinset e.val)
    (hf : f.val∈faceEdges (label i).val)
    (hDiff : nativeCutoffDiscrepant label i r s e)
    (hCanon : ∀ u∈g.toFinset,u.1<u.2) (hBound : ∀ u∈g.toFinset,u.2<n)
    (seed : Finset Edge) (y : ℕ) (hy : y∉faceVerts (label i).val)
    (hyE : y=e.val.1 ∨ y=e.val.2)
    (hSeed : seed⊆within (faceVerts (label i).val∪{y}) g.toFinset)
    (hNoOther : ∀ T∈os,T≠(label i).val → ¬faceVerts T⊆faceVerts (label i).val∪{y})
    (hLow : nativeTerminalFourExtra hinit label i B k e f r<40) :
    ∃ ℓ b,ℓ≤k ∧ b≤80 ∧ b≤ℓ ∧ ∃ c : NonincidentPaidCode n ℓ b 1520,
      let seen := (faceVerts (label i).val∪{y}).toList
      let S := nonincidentCanonicalSupport seed (label i).val seen c
      r∈nonincidentCanonicalFiber hinit label i B k 38 seen c ∧
      S⊆g.toFinset ∧ seed.card+2*(ℓ-b)+1≤S.card ∧ S.card≤seed.card+3*ℓ := by
  classical
  generalize hξ : (38 : ℕ) = ξ
  generalize hd : (1520 : ℕ) = d
  let z := (label i).val
  let seen := (faceVerts z∪{y}).toList
  let P := actualPresentation Unit g os B hinit
  have hSeen : seen.length≤4 := by
    rw [show seen.length=(faceVerts z∪{y}).card from Finset.length_toList _]
    exact (Finset.card_union_le _ _).trans (by simp [faceVerts_card])
  rcases actual_cutoff_discrepancy_enters_native_roster hinit hg ho hCanon label i r B k ξ
    s hs hGate e f hGood hf hDiff with hOver|⟨w,hLen,⟨A,hA⟩,hCharge,W,J,hJ,hR⟩
  · omega
  subst w
  let w := A.map (Prod.mk ForwardArm.left)
  let V := nativeNonincidentVisits (B:=B) W hinit
  obtain ⟨hFaces,hRecorded⟩ := actual_all_left_native_word_is_recorded A W hinit hCanon
  change V.map PivotVisit.face=A at hFaces
  have hLinks : forwardOrdinaryLinks z A := all_left_pool_has_link_chain _ _ _ W.inPool
  have hTip : e.val∈faceEdges (forwardTip z A) := by
    have h := (Finset.mem_product.mp hCharge).1
    simpa only [forwardWordCharged,(marked_all_left A).1] using h
  have hyTip : y∈faceVerts (forwardTip z A) := hyE.elim
    (fun h=>h.symm ▸ (face_edge_endpoints hTip).1)
    (fun h=>h.symm ▸ (face_edge_endpoints hTip).2)
  have hTipWord : forwardTip z A∈A := by
    rcases List.mem_cons.mp (forward_tip_in_root_or_word z A) with h|h
    · exact False.elim (hy (by rw [h] at hyTip; exact hyTip))
    · exact h
  have hAmong : ∃ T∈w.map Prod.snd,y∈faceVerts T := by
    refine ⟨forwardTip z A,?_,hyTip⟩
    simpa [w,List.map_map,Function.comp_def] using hTipWord
  have hRosterAll (T : Offer) (hT : T∈A) : T∈os ∧ T≠z := by
    let u : ForwardArm×Offer := (.left,T)
    have hu : u∈w := List.mem_map.mpr ⟨T,hT,rfl⟩
    obtain ⟨j,hj,hGet⟩ := List.mem_iff_getElem.mp hu
    let j' : Fin w.length := ⟨j,hj⟩
    have hKey : (W.key j').val=T := congrArg Prod.snd hGet
    refine ⟨?_,?_⟩
    · rw [←hKey]
      exact List.mem_toFinset.mp (W.key j').property
    · exact W.offPivot u hu
  have hLabels : ∀ v∈V,∀ x∈faceVerts v.face,x<n := by
    intro v hv x hx
    have hm : v.face∈A := by rw [←hFaces]; exact List.mem_map_of_mem hv
    have hT := hinit _ (hRosterAll _ hm).1
    have hEdge : (v.face.b,v.face.c)∈g.toFinset := List.mem_toFinset.mpr ((eligible_iff_edges.mp hT) _ (by simp [Offer.edges]))
    have hC : v.face.c<n := hBound _ hEdge
    simp only [mem_faceVerts] at hx
    rcases hx with rfl|rfl|rfl
    · exact v.face.ab.trans (v.face.bc.trans hC)
    · exact v.face.bc.trans hC
    · exact hC
  obtain ⟨c0,hDecode,hBirth⟩ := nonincident_recorded_pack_exact n z V seen hSeen hRecorded hLabels
  let b := ((wordOldBits seen.toFinset V).filter id).length
  have hVlen : V.length=A.length := by simpa using congrArg List.length hFaces
  let jobs := W.actualNames B hinit k r
  have hTraceV : timelineVisits P (forwardPaidCompilation P 0 jobs)=V :=
    native_nonincident_visits_are_word_only W hinit _
  have hRel : b=(forwardOldJobs P 0 (faceVerts z∪{y}) jobs).card := by
    rw [←actual_word_only_old_bit_count P jobs (faceVerts z∪{y}),hTraceV]
    simp [b,seen]
  have hSmall := hR.1.2.2.2.2.2
  have hOld := native_nonincident_old_count_after_preseen W hinit B k ξ r hCanon hR.1.2.2.2.1
    hR.1.2.2.2.2.1 hSmall y hy hAmong
  have hB80 : b≤80 := by rw [hRel]; exact hOld.trans (by omega)
  have hb : b≤V.length := by
    have hB := List.length_filter_le (p:=id) (wordOldBits seen.toFinset V)
    simpa only [b,word_old_bits_exact_length] using hB
  have hCast : w.length=V.length := (List.length_map _).trans hVlen.symm
  let skip := J.map (finCongr hCast).toEmbedding
  have hSkip : skip∈forwardOmissionChoices V.length d := by
    rw [mem_forwardOmissionChoices, show skip.card=J.card from Finset.card_map _]
    exact ((mem_forwardOmissionChoices w.length (38*ξ) J).mp hJ).trans (by omega)
  let c : NonincidentPaidCode n V.length b d := (c0,⟨skip,hSkip⟩)
  have hD : NonincidentDecodes z seen (unpackNonincidentDigits c.1) (V.map PivotVisit.face) := hDecode
  have hD' : NonincidentDecodes z seen (unpackNonincidentDigits c.1) A := hFaces ▸ hD
  have hJR : c.2.val.map (finCongr hCast.symm).toEmbedding=J := by
    change (J.map (finCongr hCast).toEmbedding).map (finCongr hCast.symm).toEmbedding=J
    have hId : (finCongr hCast).toEmbedding.trans (finCongr hCast.symm).toEmbedding =
        Function.Embedding.refl _ := by ext x; rfl
    rw [Finset.map_map,hId,Finset.map_refl]
  have hFiber := actual_nonincident_event_in_canonical_fiber hinit label i B k ξ seen c A hCast
    hD' r W (by simpa only [hJR] using hR)
  have hReady := ForwardJobsReady.mono P (W.actual_names_ready B hinit k r)
    (Finset.subset_union_left : faceVerts z⊆faceVerts z∪{y})
  have hChron := forward_paid_compilation_chronology P 0 (faceVerts z∪{y}) jobs hReady
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun u hu=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) u (mem_faceEdges.mp hu))
  have hSupportCard := nonincident_linked_actions_host_free_support P hHost seed (faceVerts z∪{y})
    (forwardPaidCompilation P 0 jobs) hChron hCanon hSeed z y (by simp) Finset.subset_union_left hy
    (by simpa only [hTraceV,hFaces] using hLinks)
    (by simpa only [hTraceV,hFaces] using fun T hT=>hNoOther T (hRosterAll T hT).1 (hRosterAll T hT).2)
    (by simpa only [hTraceV,hFaces] using (show ∃ T∈A,y∈faceVerts T from ⟨_,hTipWord,hyTip⟩))
  rw [hTraceV] at hSupportCard
  have hSupport := nonincident_canonical_support_of_real_word seed z seen c V hD
  have hSupport' : nonincidentCanonicalSupport seed z seen c=seed∪A.toFinset.biUnion faceEdges := by
    rw [hSupport]
    simp [nonincidentVisitFaceSupport,hFaces]
  refine ⟨V.length,b,by simpa [hVlen] using hLen,hB80,hb,c,hFiber,?_,?_,?_⟩
  · rw [hSupport']
    exact Finset.union_subset (hSeed.trans (Finset.filter_subset _ _)) (by
      intro v hv
      obtain ⟨T,hT,he⟩ := Finset.mem_biUnion.mp hv
      exact hHost T (hRosterAll T (List.mem_toFinset.mp hT)).1 he)
  · rw [hSupport]
    change (firstIntroductions seen.toFinset V).length=V.length-b at hBirth
    rw [show seen.toFinset=faceVerts z∪{y} by simp [seen]] at hBirth
    rw [hBirth] at hSupportCard
    exact hSupportCard
  · rw [hSupport']
    simpa [hVlen] using nonincident_word_face_support_card_upper seed A

end
end JSP960.TrueFourCycle
