module

public import TrueFourCyclePreplantedStoppedPairReplay
public import TrueFourCyclePreplantedStoppedOrder
public import TrueFourCycleActualStoppedMixedRawCertificate
public import TrueFourCycleStoppedMixedSupportCap
@[expose] public section

/-! Decode the real mixed chronology into clock-order chambers and
physical paired-cavity events without globally erasing the planted
core. The raw selectors stay fixed per source job. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1700000 in
theorem preplanted_stopped_mixed_decoded_lex_clock_order
    {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (k : ℕ) (seen : Finset ℕ)
    (Js : List (MixedJob O C V))
    (roots : Set C) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (hRoot : ∀ J ∈ Js, (P.data J.root).parent = none)
    (prio : MixedJob O C V → Offer → V) (hPrio : ∀ J ∈ Js, J.get = prio J ∘ P.kind)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (hKinds : ∀ T ∈ os, enabled seed T = true ∨ faceEdges T⊆seed) (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (xs : List (Action C O)) (hPrefix : xs <+: mixedTrace P k Js)
    (ty : Fin (firstIntroductions seen (timelineVisits P xs)).length → Offer)
    (M : Finset Edge) :
    let H : Chronology P seen xs := by
      obtain ⟨r,hr⟩ := hPrefix
      exact Chronology.prefix P (hr.symm ▸ mixedTrace_chronology P k Js seen hSeen)
    let L := H.birthLog P hHost hCanon hSeed
    L.repairMarks offers ⊆ M →
    (∀ i, faceVerts (ty i) = L.birthVertices i) →
    (∀ i, L.parent i false ≤ L.parent i true) →
    ∀ (F : LabelledPlane (Edge ⊕ Fin (firstIntroductions seen (timelineVisits P xs)).length)),
      (∀ x p, (x,p) ∈ F.entries none ↔
        x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p) →
      ∀ (tag : Offer → ℕ) (t : Offer → V),
        (∀ i, tag (ty i) = mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix i)) →
        (∀ i, t (ty i) = clockAtPhysicalBirthJob P k seen Js prio
            (stoppedMixedBirthIndex P k Js seen hPrefix i) (ty i)) →
        (F.mapNodes L.visibleShapeNode).shapeClockOrder M (mixedLexClock tag t) := by
  intro H L hMarks hTy hOrient F hF tag t hTag hT
  apply (L.shapeClockOrder_iff M F hF hOrient ty hTy (mixedLexClock tag t)).mpr
  intro e f hStep
  have hE := L.resourceType_owned_on_chain M ty hTy hStep.1
  have hF' := L.resourceType_owned_on_chain M ty hTy hStep.2.1
  obtain ⟨i,b,rfl,_⟩ := hE
  obtain ⟨j,c,rfl,_⟩ := hF'
  have he : L.ownsType (bornResource L i b) (ty i) := ⟨i,b,rfl,hTy i⟩
  have hf : L.ownsType (bornResource L j c) (ty j) := ⟨j,c,rfl,hTy j⟩
  have hh := preplanted_stopped_mixed_repair_birth_pair_order P k seen Js roots hRootSet hSeen hRoot prio
    hPrio hHost hCanon seed hSeed hKinds hRoots offers hOffer xs hPrefix M i j b c (ty i) (ty j) hMarks hStep he hf
  erw [L.resourceType_born ty j c, L.resourceType_born ty i b]
  erw [mixedLexClock_lt_iff, hTag i, hTag j, hT j, hT i]
  rcases lt_or_eq_of_le hh.1 with hlt | hEq
  · exact Or.inl hlt
  · exact Or.inr ⟨hEq,hh.2 hEq⟩


section

variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 1900000 in
theorem preplanted_stopped_mixed_retained_birth_count
    (P : Presentation O C g os) (k : ℕ) (seen : Finset ℕ) (Js : List (MixedJob O C ℝ))
    (hJ : 0 < Js.length)
    (roots : Set C) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (hRoot : ∀ J ∈ Js, (P.data J.root).parent = none)
    (prio : MixedJob O C ℝ → Offer → ℝ) (hPrio : ∀ J ∈ Js, J.get = prio J ∘ P.kind)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (hKinds : ∀ T ∈ os, enabled seed T = true ∨ faceEdges T⊆seed) (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (D : ℕ) (hCap : ∀ J ∈ Js, ¬ rawOfferWalkWithin offers (prio J) D)
    (xs : List (Action C O)) (hPrefix : xs <+: mixedTrace P k Js)
    (ty : Fin (firstIntroductions seen (timelineVisits P xs)).length → Offer) (M : Finset Edge) :
    let H : Chronology P seen xs := by
      obtain ⟨r,hr⟩ := hPrefix
      exact Chronology.prefix P (hr.symm ▸ mixedTrace_chronology P k Js seen hSeen)
    let L := H.birthLog P hHost hCanon hSeed
    L.repairMarks offers ⊆ M →
    (∀ i, faceVerts (ty i) = L.birthVertices i) →
    (∀ i, ty i ∈ offers) →
    (L.retainedBirths M).card ≤ 2*M.card*(Js.length*D) := by
  classical
  intro H L hMark hTy hTyOff
  let T := L.asResourceForest.chainForest M
  have hOwn (e : Edge) (he : e ∈ T.nodes) : L.ownsType e (L.resourceType ty e) :=
    L.resourceType_owned_on_chain M ty hTy he
  have hN (e : Edge) (he : e ∈ T.nodes) :
      ∃ p : Fin (firstIntroductions seen (timelineVisits P xs)).length × Bool, e = bornResource L p.1 p.2 := by
    obtain ⟨i,b,hE,_⟩ := hOwn e he
    exact ⟨(i,b),hE⟩
  choose born hBorn using hN
  let tag (e : Edge) : Fin Js.length := if he : e ∈ T.nodes then
    ⟨mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix (born e he).1),
      mixedBirthJobTag_lt_len P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix (born e he).1)⟩ else ⟨0,hJ⟩
  let clock (e : Edge) := prio (Js.get (tag e)) (L.resourceType ty e)
  have hStep (e f : Edge) (hs : T.step e f) :
      tag e ≤ tag f ∧ (tag e = tag f → clock f < clock e) := by
    have he : e ∈ T.nodes := hs.1
    have hf : f ∈ T.nodes := hs.2.1
    have hs0 := hs
    rw [hBorn e he,hBorn f hf] at hs0
    have hh := preplanted_stopped_mixed_repair_birth_pair_order P k seen Js roots hRootSet hSeen hRoot
      prio hPrio hHost hCanon seed hSeed hKinds hRoots offers hOffer xs hPrefix M
      (born e he).1 (born f hf).1 (born e he).2 (born f hf).2
      (L.resourceType ty e) (L.resourceType ty f) hMark hs0
      (hBorn e he ▸ hOwn e he) (hBorn f hf ▸ hOwn f hf)
    have hTagE : (tag e).val = mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix (born e he).1) := by
      simp only [tag,dite_eq_left he]
    have hTagF : (tag f).val = mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix (born f hf).1) := by
      simp only [tag,dite_eq_left hf]
    refine ⟨?_,?_⟩
    · change (tag e).val ≤ (tag f).val
      rw [hTagE,hTagF]
      exact hh.1
    · intro hEq
      have heq := congrArg Fin.val hEq
      rw [hTagE,hTagF] at heq
      have hL := hh.2 heq
      simpa only [clockAtPhysicalBirthJob,clock,tag,dite_eq_left he,dite_eq_left hf] using hL
  have hLen (r : L.chainRootType M) : (L.clockChains M ty r.val).length ≤ Js.length*D := by
    let ls := T.pathComponent T.nodes r.val
    let U := (L.retainedBirths M).image (L.clockRepresentative M)
    have hSub : (T.pathComponent U r.val).toFinset ⊆ ls.toFinset := by
      intro e he
      rw [List.mem_toFinset,T.pathComponent_mem] at he ⊢
      obtain ⟨⟨i,hi,rfl⟩,hRoute⟩ := And.imp_left Finset.mem_image.mp he
      exact ⟨L.rep_in_chain M hi,hRoute⟩
    have hN₁ := T.pathComponent_nodup U r.val
    have hN₂ := T.pathComponent_nodup T.nodes r.val
    have hLe := Finset.card_le_card hSub
    rw [List.toFinset_card_of_nodup hN₁,List.toFinset_card_of_nodup hN₂] at hLe
    have hRL : (L.clockChains M ty r.val).length ≤ ls.length := by
      simpa [BirthLog.clockChains,U,ls,T] using hLe
    apply hRL.trans
    have hChain := T.full_component_chain (fun _ hh => L.asResourceForest.chain_degree_at_most_one M hh) r.val
    have hLinks : ls.IsChain (fun a b => OfferAdj (L.resourceType ty a) (L.resourceType ty b)) :=
      List.IsChain.imp (fun _ _ hs => L.raw_offer_link M ty hTy hs) hChain
    have hTagSteps : ls.IsChain (fun a b => tag a ≤ tag b) :=
      List.IsChain.imp (fun a b hs => (hStep a b hs).1) hChain
    have hLocalSteps : ls.IsChain (fun a b => tag a = tag b → clock b < clock a) :=
      List.IsChain.imp (fun a b hs => (hStep a b hs).2) hChain
    have hTagOrder : ls.Pairwise (fun a b => tag a ≤ tag b) := by
      let : IsTrans Edge (fun a b => tag a ≤ tag b) := ⟨fun _ _ _ x y => x.trans y⟩
      exact List.isChain_iff_pairwise.mp hTagSteps
    have hOrder := true_birth_chain_mixed_clock_split tag clock ls hTagSteps hLocalSteps
    apply actual_mixed_chain_length_under_job_caps tag (L.resourceType ty) ls
      (fun j => prio (Js.get j)) offers D hLinks hTagOrder
    · intro j
      refine (hOrder j).imp_of_mem ?_
      intro a b ha hb hh
      have hA : tag a = j := of_decide_eq_true (List.mem_filter.mp ha).2
      have hB : tag b = j := of_decide_eq_true (List.mem_filter.mp hb).2
      simpa [clock,hA,hB] using hh
    · intro e he
      have hM := (T.pathComponent_mem T.nodes r.val e).mp he
      obtain ⟨i,b,rfl,_⟩ := hOwn e hM.1
      erw [L.resourceType_born ty i b]
      exact hTyOff i
    · intro j
      exact hCap (Js.get j) (List.get_mem _ _)
  have hK : Fintype.card (L.chainRootType M) ≤ 2*M.card := by
    rw [Fintype.card_coe]
    exact (L.asResourceForest.chain_count_le_cutpoints M).trans (L.asResourceForest.cutpoints_card_le M)
  rw [← L.clock_coordinate_card M ty hTy,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _r : L.chainRootType M, Js.length*D := Finset.sum_le_sum fun r _ => hLen r
    _ = _ * (Js.length*D) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hK


end

set_option maxHeartbeats 1900000 in
theorem preplanted_stopped_mixed_decoded_raw_certificate
    {Root : Type*} {g : Graph} {os : List Offer} {B W : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T)
    (k : ℕ) (seen : Finset ℕ) (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (roots : Set (Call Root g os B)) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (physicalCall J.root).focus)
    (hRoot : ∀ J ∈ Js, (physicalCall J.root).parent = none)
    (prio : MixedJob (Address Root g os B) (Call Root g os B) ℝ → Offer → ℝ)
    (hPrio : ∀ J ∈ Js, J.get = fun o => prio J o.2.val)
    (hInject : ∀ J ∈ Js, Function.Injective (fun o : OfferType os => prio J o.val))
    (hDepth : ∀ J ∈ Js, k + J.root.history.back.length ≤ B+1)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset) (hKinds : ∀ T ∈ os, enabled seed T = true ∨ faceEdges T⊆seed)
    (hRoots : ∀ c ∈ roots, (physicalCall c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (hCap : ∀ J ∈ Js, ¬ rawOfferWalkWithin offers (prio J) k)
    (extraMarks : Finset Edge)
    (x : OfferType os × Fin W → ℝ) (tag : Offer → Fin Js.length)
    (replica : Fin Js.length → Offer → Fin W)
    (hRaw : ∀ j : Fin Js.length, prio (Js.get j) = rawReplicaPriority os x (replica j))
    (xs : List (Action (Call Root g os B) (Address Root g os B)))
    (hPrefix : xs <+: mixedTrace (actualPresentation Root g os B hinit) k Js) :
    let P := actualPresentation Root g os B hinit
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H : Chronology P seen xs := by
      obtain ⟨r,hr⟩ := hPrefix
      exact Chronology.prefix P (hr.symm ▸ mixedTrace_chronology P k Js seen hSeen)
    let L := H.birthLog P hHost hCanon hSeed
    let ty := actualBirthType hinit seen xs
    let M := L.repairMarks offers ∪ extraMarks
    (∀ i, (tag (ty i)).val = mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix i)) →
    ∀ (F : LabelledPlane (Edge ⊕ Fin (firstIntroductions seen (timelineVisits P xs)).length)),
      (∀ a p, (a,p) ∈ F.entries none ↔
        a ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent a = p) →
      let G := F.mapNodes L.visibleShapeNode
      let J := selectedPairedShapeRequests G seed M
      let pick (q : J) := replica (tag (selectedPairOffer q))
      G.shapeClockOrder M (mixedLexClock (fun T => (tag T).val)
        (rawReplicaPriority os x (fun T => replica (tag T) T))) ∧
      certifiedFiber (Addr := fun _ : J => Address Unit g (trimOffers os G.shapeBan) B)
        (fun q (_ : Unit) =>
          (shapeReplayScanner G B k (shapeRequestTime (rawReplicaPriority os x (pick q)) 1 q.val)
            q.val).run (fun o => rawReplicaPriority os x (pick q) o.2.val))
        (fun p => p.2.2.val) () ∧
      (∀ q a,a∈((shapeReplayScanner (g:=g) (os:=os) G B k
          (shapeRequestTime (rawReplicaPriority os x (pick q)) 1 q.val) q.val).run
           (fun o=>rawReplicaPriority os x (pick q) o.2.val)).1 → enabled seed a.2.val=true) := by
  intro P hHost H L ty M hTag F hF G J pick
  have hTy := canonical_actual_birth_verts hinit hHost H hCanon hSeed
  have hOrient := canonical_birthLog_ordered hinit hHost H hCanon hSeed
  have hRep (i : Fin (firstIntroductions seen (timelineVisits P xs)).length) :
      rawReplicaPriority os x (fun T => replica (tag T) T) (ty i) =
        clockAtPhysicalBirthJob P k seen Js prio (stoppedMixedBirthIndex P k Js seen hPrefix i) (ty i) := by
    unfold clockAtPhysicalBirthJob
    have hh : (⟨mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix i),mixedBirthJobTag_lt_len P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix i)⟩ :
        Fin Js.length) = tag (ty i) := Fin.ext (hTag i).symm
    rw [hh,hRaw]
    simp only [rawReplicaPriority]
  have hLex := preplanted_stopped_mixed_decoded_lex_clock_order P k seen Js roots hRootSet
    hSeen hRoot prio (fun J hJ => hPrio J hJ) hHost hCanon seed hSeed hKinds hRoots
    offers hOffer xs hPrefix ty M Finset.subset_union_left hTy hOrient F hF (fun T => (tag T).val)
    (rawReplicaPriority os x (fun T => replica (tag T) T)) hTag hRep
  obtain ⟨s,hS,hFibre⟩ := canonical_preplanted_stopped_mixed_decoded_pairs hinit k seen Js roots hRootSet
    hSeen prio hPrio hInject hDepth hCanon seed hSeed hKinds hRoots offers hOffer hCap extraMarks xs hPrefix F hF
  have hEq (q : J) : s q = tag (selectedPairOffer q) := by
    obtain ⟨i,hi,hj⟩ := hS q
    apply Fin.ext
    rw [hi,hTag]
    exact hj
  refine ⟨hLex,?_⟩
  simpa only [hRaw,hEq,pick] using hFibre


end
end JSP960.TrueFourCycle

