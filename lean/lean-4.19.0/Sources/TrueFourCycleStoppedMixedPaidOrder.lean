module

public import TrueFourCycleStoppedMixedJobBlock
@[expose] public section

/-! Genuine first-introduction assigned clock order for any retained
pair of the stopped mixed forest. Across jobs only their address
indices order the pair; only a common job compares the times. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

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

theorem actual_stopped_mixed_repair_birth_pair_order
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
    change L.resourceRank (L.bornEdge u v) = u.val + 1
    erw [L.resourceRank_edge,max_eq_left (L.older u v).le]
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
  have hClock := actual_stopped_repair_chain_adjacent_marks_in_one_job P (prio J) J.cutoff k J.root
    (hRoot J hMem) hHost H hCa hStop hCut' hCanon hSeed hEnabled hRoots offers hOffer e f A B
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
