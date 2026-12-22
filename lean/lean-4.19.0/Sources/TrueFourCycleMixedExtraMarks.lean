module

public import TrueFourCycleMixedLexChamber
@[expose] public section

/-! The ordered mixed replay permits any additional physical end marks
(pivot, core boundary). They cut a chain but cannot falsify the native
clock comparisons on any remaining chain link. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped BigOperators List
noncomputable section

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

theorem actual_marked_chain_adjacent_marks_in_one_job
    (P : Presentation O C g os) (prio : Offer → V) (rootTime : V) (fuel : ℕ) (root : C)
    (hRoot : (P.data root).parent = none)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {prevActs tail full : List (Action C O)} {roots : Set C}
    (hCh : Chronology P seen full) (hCa : Causal P.next (roots,∅) full)
    (hsplit : full = prevActs ++ (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1 ++ tail)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (extraMarks : Finset Edge) (e f : Edge) (A B : Offer) :
    let L := hCh.birthLog P hHost hCanon hSeed
    let block := (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1
    (L.asResourceForest.chainForest (L.repairMarks offers ∪ extraMarks)).step e f →
    L.ownsType e A → L.ownsType f B →
    registeredDuringJob P L (advance P seen prevActs) block e →
    registeredDuringJob P L (advance P seen prevActs) block f →
    prio B < prio A := by
  dsimp only
  let L := hCh.birthLog P hHost hCanon hSeed
  let block := (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1
  intro hStep hA hB hRegE hRegF
  have hDep := (L.asResourceForest.chainUp_iff _ _ _).mp hStep.2.2
  have heNot : e ∉ L.repairMarks offers := by
    intro hm
    apply hDep.2
    simp only [ResourceForest.cutpoints,Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hm))
  obtain ⟨v,hv,i,b,hF,hLab,hPar⟩ := hRegF
  have hPvt : pivotResource L i = e := by
    have hPa := hDep.1
    change L.resourceParent f = some e at hPa
    rw [hF] at hPa
    exact Option.some.inj ((L.resourceParent_birth i b).symm.trans hPa)
  obtain ⟨u,w,c,o,hBlock,hV,_⟩ := firstIntro_actual_birth P hv
  change block = u ++ Action.invoke c o :: w at hBlock
  have hAt : full = (prevActs++u)++Action.invoke c o::(w++tail) := by
    rw [hsplit]
    change prevActs ++ block ++ tail = _
    rw [hBlock]
    simp only [List.append_assoc,List.cons_append]
  have hLim : (prevActs++u).length < prevActs.length + block.length := by
    rw [hBlock,List.length_append,List.length_append,List.length_cons]
    omega
  have hCall := (hAt ▸ hCh : Chronology P seen
    ((prevActs++u)++Action.invoke c o::(w++tail))).at_invoke P
  have hVSp := visit_spec P hCall.1
  have hVPar : (visit P c o).pivot = L.parent i := (congrArg PivotVisit.pivot hV.symm).trans hPar
  have hVLab : (visit P c o).third = L.label i := (congrArg PivotVisit.third hV.symm).trans hLab
  have heFocus : e ∈ (P.data c).focus := by
    have hC := hCanon _ (List.mem_toFinset.mpr (P.focusInHost _ _ hVSp.2))
    change (visit P c o).pivot false < (visit P c o).pivot true at hC
    rw [← hPvt,pivotResource,← hVPar,edge_of_le hC.le]
    exact hVSp.2
  have hOwn : L.ownsType f (P.kind o) := by
    refine ⟨i,b,hF,?_⟩
    rw [← hVSp.1,(visit P c o).verts,hVLab,hVPar]
    rfl
  have hEq := L.ownsType_unique hOwn hB
  have hNovel := registeredDuringJob_novel_focus P L _ block e hRegE
  have hIneq := actual_job_unmarked_focus_birth_clock P prio rootTime fuel root hRoot hHost
    hCh hCa hsplit hCanon hSeed hEnabled hRoots offers hOffer e hNovel hAt hLim heFocus heNot A hA
  rwa [hEq] at hIneq


private theorem equal_length_job_locators {Y : Type*} {L pre pre' post post' : List Y} {J J' : Y}
    (h : L = pre ++ J::post) (h' : L = pre' ++ J'::post') (hl : pre.length = pre'.length) :
    pre = pre' ∧ J = J' ∧ post = post' := by
  have hp : pre <+: L := ⟨J::post,h.symm⟩
  have hp' : pre' <+: L := ⟨J'::post',h'.symm⟩
  have he : pre = pre' := (List.prefix_iff_eq_take.mp hp).trans
    ((congrArg (fun n => L.take n) hl).trans (List.prefix_iff_eq_take.mp hp').symm)
  subst pre'
  obtain ⟨hJ,hPost⟩ := List.cons.inj (List.append_cancel_left (h.symm.trans h'))
  exact ⟨rfl,hJ,hPost⟩

private theorem get_job_at_tag {Y : Type*} {L pre post : List Y} {J : Y}
    (h : L = pre ++ J::post) (j : Fin L.length) (hTag : j.val = pre.length) :
    L.get j = J := by
  have hG : L[j.val]? = some J := by
    rw [hTag,h,List.getElem?_append_right le_rfl]
    simp
  rw [List.getElem?_eq_getElem j.isLt] at hG
  exact Option.some.inj hG



theorem actual_mixed_marked_birth_pair_order
    (P : Presentation O C g os) (k : ℕ) (seen : Finset ℕ) (Js : List (MixedJob O C V))
    (roots : Set C) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (hRoot : ∀ J ∈ Js, (P.data J.root).parent = none)
    (prio : MixedJob O C V → Offer → V) (hPrio : ∀ J ∈ Js, J.get = prio J ∘ P.kind)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (extraMarks : Finset Edge) (i j : Fin (mixedPhysicalBirths P k seen Js).length) (b c : Bool) (A B : Offer) :
    let L := (mixedTrace_chronology P k Js seen hSeen).birthLog P hHost hCanon hSeed
    let e := bornResource L i b
    let f := bornResource L j c
    let ti := mixedBirthJobTag P k seen Js i
    let tj := mixedBirthJobTag P k seen Js j
    (L.asResourceForest.chainForest (L.repairMarks offers ∪ extraMarks)).step e f →
    L.ownsType e A → L.ownsType f B →
    ti ≤ tj ∧ (ti = tj → clockAtPhysicalBirthJob P k seen Js prio j B <
      clockAtPhysicalBirthJob P k seen Js prio i A) := by
  dsimp only
  let H := mixedTrace_chronology P k Js seen hSeen
  let L := H.birthLog P hHost hCanon hSeed
  let e := bornResource L i b
  let f := bornResource L j c
  intro hS hA hB
  have hIntro := (H.invoked_legal P hHost).first_legal
  have hRank (i₀ : Fin (mixedPhysicalBirths P k seen Js).length) (b₀ : Bool) :
      L.resourceRank (bornResource L i₀ b₀) = i₀.val+1 := by
    change L.resourceRank (L.bornEdge i₀ b₀) = i₀.val + 1
    erw [L.resourceRank_edge,max_eq_left (L.older i₀ b₀).le]
    exact hIntro.rank_of_get i₀
  have hF := (L.asResourceForest.chainForest (L.repairMarks offers ∪ extraMarks)).depth_strict _ hS.2.1 _ hS.2.2
  change L.resourceRank e < L.resourceRank f at hF
  dsimp only [e,f] at hF
  rw [hRank,hRank] at hF
  refine ⟨mixedBirthJobTag_mono P k seen Js (show i.val ≤ j.val by omega),?_⟩
  intro hEq
  obtain ⟨pre,J,post,hJs,hi,hiR⟩ :=
    mixedBirthJobTag_legitimate_registration P k seen Js hSeen hHost hCanon seed hSeed i b
  obtain ⟨pre',J',post',hJs',hj,hjR⟩ :=
    mixedBirthJobTag_legitimate_registration P k seen Js hSeen hHost hCanon seed hSeed j c
  obtain ⟨hp,hJ,hPo⟩ := equal_length_job_locators hJs hJs' (hi.symm.trans (hEq.trans hj))
  subst pre' J' post'
  have hMem : J ∈ Js := hJs.symm ▸ List.mem_append_right _ List.mem_cons_self
  have hSplit : mixedTrace P k Js =
      mixedTrace P k pre ++ (timed (prio J ∘ P.kind) P.catalog P.next k J.root J.cutoff).1 ++
        mixedTrace P k post := by
    rw [hJs,mixedTrace_append]
    simp [mixedTrace,mixedJobTrace,hPrio J hMem,List.append_assoc]
  have hC := mixedTrace_causal P k Js (roots,∅) hRootSet
  have hClock := actual_marked_chain_adjacent_marks_in_one_job P (prio J) J.cutoff k J.root
    (hRoot J hMem) hHost H hC hSplit hCanon hSeed hEnabled hRoots offers hOffer extraMarks e f A B
    hS hA hB (by simpa [mixedJobTrace,hPrio J hMem] using hiR)
    (by simpa [mixedJobTrace,hPrio J hMem] using hjR)
  unfold clockAtPhysicalBirthJob
  have hGi : Js.get ⟨mixedBirthJobTag P k seen Js i,mixedBirthJobTag_lt_len P k seen Js i⟩ = J :=
    get_job_at_tag hJs _ hi
  have hGj : Js.get ⟨mixedBirthJobTag P k seen Js j,mixedBirthJobTag_lt_len P k seen Js j⟩ = J :=
    get_job_at_tag hJs _ hj
  rw [hGi,hGj]
  exact hClock


set_option maxHeartbeats 1700000 in
theorem actual_mixed_marked_decoded_lex_clock_order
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
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (extraMarks : Finset Edge) (ty : Fin (mixedPhysicalBirths P k seen Js).length → Offer) :
    let L := (mixedTrace_chronology P k Js seen hSeen).birthLog P hHost hCanon hSeed
    let M := L.repairMarks offers ∪ extraMarks
    (∀ i, faceVerts (ty i) = L.birthVertices i) →
    (∀ i, L.parent i false ≤ L.parent i true) →
    ∀ (F : LabelledPlane (Edge ⊕ Fin (mixedPhysicalBirths P k seen Js).length)),
      (∀ x p, (x,p) ∈ F.entries none ↔
        x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p) →
      ∀ (tag : Offer → ℕ) (t : Offer → V),
        (∀ i, tag (ty i) = mixedBirthJobTag P k seen Js i) →
        (∀ i, t (ty i) = clockAtPhysicalBirthJob P k seen Js prio i (ty i)) →
        (F.mapNodes L.visibleShapeNode).shapeClockOrder M (mixedLexClock tag t) := by
  dsimp only
  let L := (mixedTrace_chronology P k Js seen hSeen).birthLog P hHost hCanon hSeed
  let M := L.repairMarks offers ∪ extraMarks
  intro hTy hOrient F hF tag t hTag hT
  apply (L.shapeClockOrder_iff M F hF hOrient ty hTy (mixedLexClock tag t)).mpr
  intro e f hStep
  have hE := L.resourceType_owned_on_chain M ty hTy hStep.1
  have hF' := L.resourceType_owned_on_chain M ty hTy hStep.2.1
  obtain ⟨i,b,rfl,_⟩ := hE
  obtain ⟨j,c,rfl,_⟩ := hF'
  have he : L.ownsType (bornResource L i b) (ty i) := ⟨i,b,rfl,hTy i⟩
  have hf : L.ownsType (bornResource L j c) (ty j) := ⟨j,c,rfl,hTy j⟩
  have hh := actual_mixed_marked_birth_pair_order P k seen Js roots hRootSet hSeen hRoot prio
    hPrio hHost hCanon seed hSeed hEnabled hRoots offers hOffer extraMarks i j b c (ty i) (ty j) hStep he hf
  erw [L.resourceType_born,L.resourceType_born,mixedLexClock_lt_iff,hTag,hTag,hT,hT]
  rcases lt_or_eq_of_le hh.1 with hlt | hEq
  · exact Or.inl hlt
  · exact Or.inr ⟨hEq,hh.2 hEq⟩



theorem actual_mixed_marked_retained_birth_count
    (P : Presentation O C g os) (k : ℕ) (seen : Finset ℕ) (Js : List (MixedJob O C ℝ))
    (hJ : 0 < Js.length)
    (roots : Set C) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (hRoot : ∀ J ∈ Js, (P.data J.root).parent = none)
    (prio : MixedJob O C ℝ → Offer → ℝ) (hPrio : ∀ J ∈ Js, J.get = prio J ∘ P.kind)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (D : ℕ) (hCap : ∀ J ∈ Js, ¬ rawOfferWalkWithin offers (prio J) D)
    (extraMarks : Finset Edge) (ty : Fin (mixedPhysicalBirths P k seen Js).length → Offer) :
    let L := (mixedTrace_chronology P k Js seen hSeen).birthLog P hHost hCanon hSeed
    let M := L.repairMarks offers ∪ extraMarks
    (∀ i, faceVerts (ty i) = L.birthVertices i) →
    (∀ i, ty i ∈ offers) →
    (L.retainedBirths M).card ≤ 2*M.card*(Js.length*D) := by
  classical
  dsimp only
  let H := mixedTrace_chronology P k Js seen hSeen
  let L := H.birthLog P hHost hCanon hSeed
  let M := L.repairMarks offers ∪ extraMarks
  let T := L.asResourceForest.chainForest M
  intro hTy hTyOff
  have hOwn (e : Edge) (he : e ∈ T.nodes) : L.ownsType e (L.resourceType ty e) :=
    L.resourceType_owned_on_chain M ty hTy he
  have hN (e : Edge) (he : e ∈ T.nodes) :
      ∃ p : Fin (mixedPhysicalBirths P k seen Js).length × Bool, e = bornResource L p.1 p.2 := by
    obtain ⟨i,b,hE,_⟩ := hOwn e he
    exact ⟨(i,b),hE⟩
  choose born hBorn using hN
  let tag (e : Edge) : Fin Js.length := if he : e ∈ T.nodes then
    ⟨mixedBirthJobTag P k seen Js (born e he).1,
      mixedBirthJobTag_lt_len P k seen Js (born e he).1⟩ else ⟨0,hJ⟩
  let clock (e : Edge) := prio (Js.get (tag e)) (L.resourceType ty e)
  have hStep (e f : Edge) (hs : T.step e f) :
      tag e ≤ tag f ∧ (tag e = tag f → clock f < clock e) := by
    have he : e ∈ T.nodes := hs.1
    have hf : f ∈ T.nodes := hs.2.1
    have hs0 := hs
    rw [hBorn e he,hBorn f hf] at hs0
    have hh := actual_mixed_marked_birth_pair_order P k seen Js roots hRootSet hSeen hRoot
      prio hPrio hHost hCanon seed hSeed hEnabled hRoots offers hOffer extraMarks
      (born e he).1 (born f hf).1 (born e he).2 (born f hf).2
      (L.resourceType ty e) (L.resourceType ty f) hs0
      (hBorn e he ▸ hOwn e he) (hBorn f hf ▸ hOwn f hf)
    have hTagE : (tag e).val = mixedBirthJobTag P k seen Js (born e he).1 := by
      simp only [tag,dite_eq_left he]
    have hTagF : (tag f).val = mixedBirthJobTag P k seen Js (born f hf).1 := by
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
      erw [L.resourceType_born]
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
end JSP960.TrueFourCycle
