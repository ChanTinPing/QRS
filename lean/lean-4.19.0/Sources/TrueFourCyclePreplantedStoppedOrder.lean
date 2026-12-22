module

public import TrueFourCycleStoppedMixedPaidOrder
@[expose] public section

/-! The real decreasing-time ancestry comparison with named core
types still enabled in the physical program. At each use of admission
the tested parent has the marked ordinary nonseed edge, so it cannot
be an internal core face. Mixed jobs keep separate priority orders. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

section
variable (P : Presentation O C g os)
theorem preplanted_invocation_below_unmarked_birth_local_job
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full : List (Action C O)} {roots : Set C}
    (h : Chronology P seen full) (hc : Causal P.next (roots,∅) full)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hKinds : ∀ T ∈ os, enabled seed T = true ∨ faceEdges T⊆seed)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (prio : Offer → V) (rootTime : V) (e : Edge) (limit : ℕ)
    (hClock : ∀ early late c o, full = early++Action.invoke c o::late →
      early.length < limit → e ∈ (P.data c).focus →
      prio (P.kind o) < actualCut P prio rootTime c) :
    let L := h.birthLog P hHost hCanon hSeed
    ∀ early late c o, full = early++Action.invoke c o::late →
    early.length < limit → e ∈ (P.data c).focus → e ∉ L.repairMarks offers →
      ∀ T, L.ownsType e T → prio (P.kind o) < prio T := by
  intro L
  suffices go : ∀ k (early : List (Action C O)), early.length = k →
      ∀ late c o, full = early++Action.invoke c o::late →
      early.length < limit → e ∈ (P.data c).focus → e ∉ L.repairMarks offers →
        ∀ T, L.ownsType e T → prio (P.kind o) < prio T by
    intro early
    exact go early.length early rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro early hk late c o hx hLimit he hUn T hOwn
    have heOrd : e ∈ L.ordinary := by
      obtain ⟨i,b,rfl,_⟩ := hOwn
      exact L.bornEdge_ordinary i b
    have heSeed : e ∉ seed := by
      obtain ⟨i,b,rfl,_⟩ := hOwn
      exact L.bornEdge_not_seed i b
    have hAt := (hx ▸ h : Chronology P seen (early++Action.invoke c o::late))
    have hcAt := (hx ▸ hc : Causal P.next (roots,∅) (early++Action.invoke c o::late))
    have hP : prio (P.kind o) < actualCut P prio rootTime c :=
      hClock early late c o hx hLimit he
    rcases hcAt.invoke_caller_source with hRoot | ⟨d,p,hPrev,hNext⟩
    · exact (heSeed (hRoots c hRoot he)).elim
    subst c
    have hSource := hAt.prefix P
    have hV := hSource.invoked_face_known P hPrev
    have hM := (P.sound d p hV.1).1
    rw [actualCut_next P prio rootTime hV.1] at hP
    have heFace : e ∈ faceEdges (P.kind p) := by
      rw [P.childFocus d p hV.1] at he
      exact (Finset.mem_sdiff.mp he).1
    have hEn : L.enrolled = advance P seen full := h.birthLog_enrolled P hHost hCanon hSeed
    have hExtend : advance P seen early ⊆ L.enrolled := by
      rw [hEn,hx,advance_append]
      exact advance_extends P _ _
    have hAdmission : L.asEnrollment.admitted (P.kind p) := ⟨L.known_face_registered _
      (hHost _ hM) (hV.2.trans hExtend),(hKinds _ hM).resolve_right (fun hh=>heSeed (hh heFace))⟩
    have hB : L.asEnrollment.birthFace (P.kind p) := by
      by_contra hNot
      exact hUn (Finset.mem_union_left _ (exceptional_ordinary_contact_marked
        (hOffer _ hM) hAdmission hNot heFace heOrd))
    obtain ⟨i,hi⟩ := L.birthFace_index hB
    rw [L.birthFace_edges i hi] at heFace
    simp only [Finset.mem_insert,Finset.mem_singleton] at heFace
    rcases heFace with hPivot | hS | hS
    · have hzFace : L.label i ∈ faceVerts (P.kind p) := by
        rw [hi]
        simp
      obtain ⟨u,v,a,b,ha,hLabel,hPivot',_⟩ :=
        h.full_birth_before_at P hHost hx hCanon hSeed i (hV.2 hzFace)
      have hU : u.length < k := by
        have hh := congrArg List.length ha
        simp only [List.length_append,List.length_cons,hk] at hh
        omega
      have hSplit : full = u++Action.invoke a b::(v++Action.invoke (P.next p) o::late) := by
        rw [hx,ha]
        simp only [List.append_assoc,List.cons_append]
      have hca := (hSplit ▸ h :
        Chronology P seen (u++Action.invoke a b::(v++Action.invoke (P.next p) o::late))).at_invoke P
      have hInfo := visit_spec P hca.1
      have hF : e ∈ (P.data a).focus := by
        have hPvt : ((visit P a b).pivot false,(visit P a b).pivot true) ∈ (P.data a).focus := hInfo.2
        have hCan := hCanon _ (List.mem_toFinset.mpr (P.focusInHost _ _ hPvt))
        change (visit P a b).pivot false < (visit P a b).pivot true at hCan
        rw [hPivot,← hPivot',edge_of_le hCan.le]
        exact hPvt
      have hEq : P.kind b = P.kind p := by
        apply offer_eq_of_verts_eq
        rw [← hInfo.1,(visit P a b).verts,hLabel,hPivot',hi]
      have hs := ih u.length hU u rfl _ a b hSplit (by omega) hF hUn T hOwn
      rw [hEq] at hs
      exact hP.trans hs
    · rwa [L.ownsType_unique hOwn ⟨i,false,hS,hi⟩]
    · rwa [L.ownsType_unique hOwn ⟨i,true,hS,hi⟩]

end

private theorem preplanted_stopped_current_job_invoke_of_novel_focus
    (P : Presentation O C g os) (prio : Offer → V) (rootTime : V) (fuel : ℕ) (root : C)
    {seen : Finset ℕ} {prevActs block tail full : List (Action C O)}
    (hCh : Chronology P seen full)
    (hsplit : full = prevActs ++ block ++ tail)
    (hPrefix : block <+: (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1)
    (e : Edge) (hnovel : e.1 ∉ advance P seen prevActs ∨ e.2 ∉ advance P seen prevActs)
    {early late : List (Action C O)} {c : C} {o : O}
    (hAt : full = early ++ Action.invoke c o :: late)
    (hLim : early.length < prevActs.length + block.length)
    (he : e ∈ (P.data c).focus) :
    Action.invoke c o ∈ (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1 := by
  have hEnd : early.length < prevActs.length + block.length := hLim
  have hStart : prevActs.length ≤ early.length := by
    by_contra! h
    have hp : prevActs <+: full := ⟨block++tail,by simpa only [List.append_assoc] using hsplit.symm⟩
    have hE : early <+: full := ⟨Action.invoke c o::late,hAt.symm⟩
    have hEP : early <+: prevActs := by
      rw [List.prefix_iff_eq_take.mp hE,List.prefix_iff_eq_take.mp hp]
      exact List.take_prefix_take_left h.le
    obtain ⟨rest,hr⟩ := hEP
    have hIn : advance P seen early ⊆ advance P seen prevActs := by
      rw [← hr,advance_append]
      exact advance_extends P _ _
    have heNow := ((hAt ▸ hCh : Chronology P seen
      (early++Action.invoke c o::late)).at_invoke P).2 e he
    exact hnovel.elim (fun h₁ => h₁ (hIn heNow.1)) (fun h₂ => h₂ (hIn heNow.2))
  have hNth : full[early.length]? = some (Action.invoke c o) := by
    rw [hAt,List.getElem?_append_right le_rfl]
    simp
  rw [show full = prevActs ++ (block ++ tail) from by simpa only [List.append_assoc] using hsplit,
    List.getElem?_append_right hStart,List.getElem?_append_left (show early.length-prevActs.length < block.length by omega)] at hNth
  exact hPrefix.subset (List.mem_of_getElem? hNth)

/-- If the unmarked physical focus was not available at this job's
start, the decreasing earlier-birth comparison uses only this
job's genuine raw tape. It remains valid when other jobs precede
or follow it in the full observed geometry. -/
theorem preplanted_stopped_job_unmarked_focus_birth_clock
    (P : Presentation O C g os) (prio : Offer → V) (rootTime : V) (fuel : ℕ) (root : C)
    (hRoot : (P.data root).parent = none)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {prevActs block tail full : List (Action C O)} {roots : Set C}
    (hCh : Chronology P seen full) (hCa : Causal P.next (roots,∅) full)
    (hsplit : full = prevActs ++ block ++ tail)
    (hPrefix : block <+: (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hKinds : ∀ T ∈ os, enabled seed T = true ∨ faceEdges T⊆seed)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (e : Edge) (hnovel : e.1 ∉ advance P seen prevActs ∨ e.2 ∉ advance P seen prevActs)
    {early late : List (Action C O)} {c : C} {o : O}
    (hAt : full = early ++ Action.invoke c o :: late)
    (hLim : early.length < prevActs.length + block.length)
    (he : e ∈ (P.data c).focus) :
    let L := hCh.birthLog P hHost hCanon hSeed
    e ∉ L.repairMarks offers →
    ∀ T, L.ownsType e T → prio (P.kind o) < prio T := by
  dsimp only
  refine preplanted_invocation_below_unmarked_birth_local_job P hHost hCh hCa hCanon hSeed hKinds hRoots
    offers hOffer prio rootTime e _ ?_ early late c o hAt hLim he
  intro early' late' c' o' hAt' hLim' he'
  have hM := preplanted_stopped_current_job_invoke_of_novel_focus P prio rootTime fuel root hCh hsplit hPrefix e hnovel
    hAt' hLim' he'
  have hCut : rootTime = actualCut P prio rootTime root := by simp [actualCut,hRoot]
  exact timed_invocation_cut P prio rootTime fuel root rootTime hCut c' o' hM

theorem preplanted_stopped_repair_chain_adjacent_marks_in_one_job
    (P : Presentation O C g os) (prio : Offer → V) (rootTime : V) (fuel : ℕ) (root : C)
    (hRoot : (P.data root).parent = none)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {prevActs block tail full : List (Action C O)} {roots : Set C}
    (hCh : Chronology P seen full) (hCa : Causal P.next (roots,∅) full)
    (hsplit : full = prevActs ++ block ++ tail)
    (hPrefix : block <+: (timed (prio ∘ P.kind) P.catalog P.next fuel root rootTime).1)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hKinds : ∀ T ∈ os, enabled seed T = true ∨ faceEdges T⊆seed) (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (e f : Edge) (A B : Offer) (M : Finset Edge) :
    let L := hCh.birthLog P hHost hCanon hSeed
    L.repairMarks offers ⊆ M → (L.asResourceForest.chainForest M).step e f →
    L.ownsType e A → L.ownsType f B →
    registeredDuringJob P L (advance P seen prevActs) block e →
    registeredDuringJob P L (advance P seen prevActs) block f →
    prio B < prio A := by
  dsimp only
  let L := hCh.birthLog P hHost hCanon hSeed
  intro hMarks hStep hA hB hRegE hRegF
  have hDep := (L.asResourceForest.chainUp_iff _ _ _).mp hStep.2.2
  have heNot : e ∉ L.repairMarks offers := by
    intro hm
    apply hDep.2
    simp only [ResourceForest.cutpoints,Finset.mem_union]
    exact Or.inl (Or.inl (hMarks hm))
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
  have hIneq := preplanted_stopped_job_unmarked_focus_birth_clock P prio rootTime fuel root hRoot hHost
    hCh hCa hsplit hPrefix hCanon hSeed hKinds hRoots offers hOffer e hNovel hAt hLim heFocus heNot A hA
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

theorem preplanted_stopped_mixed_repair_birth_pair_order
    (P : Presentation O C g os) (k : ℕ) (seen : Finset ℕ) (Js : List (MixedJob O C V))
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
    (marks : Finset Edge)
    (i j : Fin (firstIntroductions seen (timelineVisits P xs)).length) (b c : Bool) (A B : Offer) :
    let H : Chronology P seen xs := by
      obtain ⟨r,hr⟩ := hPrefix
      exact Chronology.prefix P (hr.symm ▸ mixedTrace_chronology P k Js seen hSeen)
    let L := H.birthLog P hHost hCanon hSeed
    let e := bornResource L i b
    let f := bornResource L j c
    let i' := stoppedMixedBirthIndex P k Js seen hPrefix i
    let j' := stoppedMixedBirthIndex P k Js seen hPrefix j
    let ti := mixedBirthJobTag P k seen Js i'
    let tj := mixedBirthJobTag P k seen Js j' 
    L.repairMarks offers ⊆ marks → (L.asResourceForest.chainForest marks).step e f →
    L.ownsType e A → L.ownsType f B →
    ti ≤ tj ∧ (ti = tj → clockAtPhysicalBirthJob P k seen Js prio j' B <
      clockAtPhysicalBirthJob P k seen Js prio i' A) := by
  intro H L e f i' j' ti tj hMark hS hA hB
  have hIntro := (H.invoked_legal P hHost).first_legal
  have hRank (u : Fin (firstIntroductions seen (timelineVisits P xs)).length) (v : Bool) :
      L.resourceRank (bornResource L u v) = u.val+1 := by
    change L.resourceRank (edge (L.label u) (L.parent u v)) = u.val+1
    rw [L.resourceRank_edge, max_eq_left (L.older u v).le]
    exact hIntro.rank_of_get u
  have hF := (L.asResourceForest.chainForest marks).depth_strict _ hS.2.1 _ hS.2.2
  change L.resourceRank (bornResource L i b) < L.resourceRank (bornResource L j c) at hF
  rw [hRank,hRank] at hF
  refine ⟨mixedBirthJobTag_mono P k seen Js (show i'.val ≤ j'.val by
    change i.val ≤ j.val
    omega),?_⟩
  intro hEq
  let vp := (firstIntroductions seen (timelineVisits P xs)).get i
  let vq := (firstIntroductions seen (timelineVisits P xs)).get j
  obtain ⟨u,v,g₁,o₁,hTrace₁,hVisit₁,hFresh₁⟩ := firstIntro_actual_birth P
    (show vp ∈ firstIntroductions seen (timelineVisits P xs) from List.get_mem _ _)
  obtain ⟨w,z,g₂,o₂,hTrace₂,hVisit₂,hFresh₂⟩ := firstIntro_actual_birth P
    (show vq ∈ firstIntroductions seen (timelineVisits P xs) from List.get_mem _ _)
  have hf₁ : (visit P g₁ o₁).third ∉ advance P seen u := hVisit₁ ▸ hFresh₁
  have hf₂ : (visit P g₂ o₂).third ∉ advance P seen w := hVisit₂ ▸ hFresh₂
  obtain ⟨pre,J,post,l,r,hJs,hi,hJ₁,hu⟩ :=
    stopped_actual_fresh_birth_source_job P k Js seen hPrefix hSeen hHost hCanon seed hSeed i
      hTrace₁ (congrArg PivotVisit.third hVisit₁.symm) hf₁
  obtain ⟨pre',J',post',l',r',hJs',hj,hJ₂,hw⟩ :=
    stopped_actual_fresh_birth_source_job P k Js seen hPrefix hSeen hHost hCanon seed hSeed j
      hTrace₂ (congrArg PivotVisit.third hVisit₂.symm) hf₂
  obtain ⟨hPre,hJob,hPost⟩ := equal_length_job_locators hJs hJs' (hi.symm.trans (hEq.trans hj))
  subst pre' J' post'
  have hMem : J ∈ Js := hJs.symm ▸ List.mem_append_right _ List.mem_cons_self
  have hSome : (mixedTrace P k pre).length ≤ xs.length := by
    rw [hTrace₁,hu]
    simp only [List.length_append,List.length_cons]
    omega
  obtain ⟨block,tail,hStop,hCut,hBlock⟩ := stopped_prefix_own_job_block P k hJs hPrefix hSome
  obtain ⟨t₁,hBlock₁⟩ := hBlock hTrace₁ hJ₁ hu
  obtain ⟨t₂,hBlock₂⟩ := hBlock hTrace₂ hJ₂ hw
  have hReg₁ : registeredDuringJob P L (advance P seen (mixedTrace P k pre)) block e :=
    stopped_registration_in_job_block P L hBlock₁ (hu ▸ hf₁) i b
      (congrArg PivotVisit.third hVisit₁.symm) (congrArg PivotVisit.pivot hVisit₁.symm)
  have hReg₂ : registeredDuringJob P L (advance P seen (mixedTrace P k pre)) block f :=
    stopped_registration_in_job_block P L hBlock₂ (hw ▸ hf₂) j c
      (congrArg PivotVisit.third hVisit₂.symm) (congrArg PivotVisit.pivot hVisit₂.symm)
  have hCa : Causal P.next (roots,∅) xs := by
    obtain ⟨r,hr⟩ := hPrefix
    exact Causal.prefix (hr.symm ▸ mixedTrace_causal P k Js (roots,∅) hRootSet)
  have hCut' : block <+: (timed (prio J ∘ P.kind) P.catalog P.next k J.root J.cutoff).1 := by
    simpa only [mixedJobTrace,hPrio J hMem] using hCut
  have hClock := preplanted_stopped_repair_chain_adjacent_marks_in_one_job P (prio J) J.cutoff k J.root
    (hRoot J hMem) hHost H hCa hStop hCut' hCanon hSeed hKinds hRoots offers hOffer e f A B
    marks hMark hS hA hB hReg₁ hReg₂
  unfold clockAtPhysicalBirthJob
  have hGi : Js.get ⟨mixedBirthJobTag P k seen Js i',mixedBirthJobTag_lt_len P k seen Js i'⟩ = J :=
    get_job_at_tag hJs _ hi
  have hGj : Js.get ⟨mixedBirthJobTag P k seen Js j',mixedBirthJobTag_lt_len P k seen Js j'⟩ = J :=
    get_job_at_tag hJs _ hj
  rw [hGi,hGj]
  exact hClock


end
end JSP960.TrueFourCycle

