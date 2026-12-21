module

public import TrueFourCycleNativeUntouchedCorePort
@[expose] public section

/-! Route attribution is per actual job, but lane disjointness is
checked in the common enrollment history. Different jobs can have
the same root address or a different priority selector. No prefix
of one job is reconstructed from an invocation in another job. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 1500000 in
theorem actual_clean_local_prefix_lanes
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hClean : extraSnapshot P seed seen xs=∅)
    (ys : List (Action C O)) (hys : ys⊆xs)
    (r : C) (hr : (P.data r).focus⊆seed)
    (hLocal : Causal P.next ({r},∅) ys) :
    let hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
    let L := h.birthLog P hHost hCanon hSeed
    let F := birthLogBoundaryForest L (L.repairMarks offers)
    ∀ c o,Action.read c o∈ys → ∀ e∈(P.data c).focus,
      oldTouchedConePort P seed {r} ys (F.nearestCore e) := by
  classical
  intro hSeed L F
  have hA := clean_preplanted_entered_branches_have_one_actual_attachment
    P hHost h hc hCanon hAll hRoots offers hOffer hClean
  have hCore : F.core=seed := hA.1
  let U (c : C) := NamedPrefixReach P seed ({r} : Set C) ys c ∧ (P.data c).focus⊆seed
  let Good (c : C) := U c ∨ ∃ a, oldTouchedConePort P seed {r} ys a ∧
    ∀ e∈(P.data c).focus,e∉seed ∧ F.nearestCore e=a
  have hG := (hLocal.good_callers (G:=Good) ?_ ?_).1
  · intro c o ho e he
    rcases hG c o ho with ⟨hR,hF⟩|⟨a,ha,hOwn⟩
    · have heC : e∈F.core := hCore.symm ▸ hF he
      rw [F.nearestCore_identity heC]
      exact ⟨c,hR,he⟩
    · exact (hOwn e he).2.symm ▸ ha
  · refine ⟨?_,by simp⟩
    intro c hcr
    obtain rfl := hcr
    exact Or.inl ⟨.root rfl,hr⟩
  · intro c o ho hg
    have hi := hys ho
    have hC := (h.invoked_face_known P hi).1
    obtain ⟨e,he,hE⟩ := (P.sound c o hC).2.2
    have heT := mem_faceEdges.mpr hE
    by_cases hN : faceEdges (P.kind o)⊆seed
    · rcases hg with ⟨hR,_⟩|⟨_,_,hO⟩
      · refine Or.inl ⟨.next hR ho hN,?_⟩
        intro f hf
        exact hN ((Finset.mem_sdiff.mp ((P.childFocus c o hC) ▸ hf)).1)
      · exact ((hO e he).1 (hN heT)).elim
    · obtain ⟨a,_,hFace,hChild⟩ := hA.2.1 c o hi hN
      refine Or.inr ⟨a,?_,hChild⟩
      rcases hg with ⟨hR,hF⟩|⟨b,hb,hO⟩
      · have heC : e∈F.core := hCore.symm ▸ hF he
        have hEq : a=e := (hFace e heT).symm.trans (F.nearestCore_identity heC)
        exact hEq.symm ▸ ⟨c,hR,he⟩
      · have hEq := (hFace e heT).symm.trans (hO e he).2
        exact hEq.symm ▸ hb

set_option maxHeartbeats 1600000 in
theorem actual_clean_untouched_port_unread_across_local_jobs
    {J : Type*} (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers : Finset Offer) (hOffer : ∀ T,T∈offers↔T∈os)
    (hClean : extraSnapshot P seed seen xs=∅)
    (parts : J→List (Action C O)) (rs : J→C) (hParts : ∀ j,parts j⊆xs)
    (hR : ∀ j,(P.data (rs j)).focus⊆seed)
    (hLocal : ∀ j,Causal P.next ({rs j},∅) (parts j))
    (hCover : ∀ c o,Action.read c o∈xs → ∃ j,Action.read c o∈parts j)
    (a : Edge) (ha : a∈seed)
    (hUnt : ∀ j,¬oldTouchedConePort P seed {rs j} (parts j) a)
    {T : Offer} (hT : T∈os) (hTa : a∈faceEdges T) (hn : ¬faceEdges T⊆seed) :
    ∀ c o,Action.read c o∈xs → P.kind o≠T := by
  classical
  let hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
  let L := h.birthLog P hHost hCanon hSeed
  let F := birthLogBoundaryForest L (L.repairMarks offers)
  have hEx : L.extra=∅ := (h.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hClean
  have hF : F.core=seed := birthLogBoundaryForest_of_empty_extra_core L offers hEx
  have haF : a∈F.core := hF.symm ▸ ha
  have hTA : T∈registeredLaneCatalog L offers a := by
    apply Finset.mem_filter.mpr
    refine ⟨(hOffer T).mpr hT,?_,fun h=>hn (hF ▸ h),a,F.coreIn haF,hTa,F.nearestCore_identity haF⟩
    exact (preplanted_enabled_or_inside P seed seen hHost hAll _ hT).resolve_right hn
  intro c o ho heq
  obtain ⟨j,hj⟩ := hCover c o ho
  obtain ⟨e,he,heT⟩ := (P.sound c o (h.read_focus_known_at_end P ho).1).2.2
  have hb : oldTouchedConePort P seed {rs j} (parts j) (F.nearestCore e) :=
    actual_clean_local_prefix_lanes P hHost h hc hCanon hAll hRoots offers
      (fun T=>(hOffer T).mpr) hClean (parts j) (hParts j) (rs j) (hR j) (hLocal j) c o hj e he
  have hbNe : F.nearestCore e≠a := fun hEq=>hUnt j (hEq ▸ hb)
  have heOrd : e∈L.ordinary∪L.extra :=
    actual_registered_focus_at_read P h hHost hCanon seed hSeed ho he
  have heN : e∈F.nodes := by
    change e∈within L.enrolled L.host
    rw [←L.enrolled_partition]
    exact heOrd
  have hTE : T∈registeredLaneCatalog L offers (F.nearestCore e) := by
    apply Finset.mem_filter.mpr
    refine ⟨(hOffer T).mpr hT,?_,fun h=>hn (hF ▸ h),e,heN,heq ▸ mem_faceEdges.mpr heT,rfl⟩
    exact (preplanted_enabled_or_inside P seed seen hHost hAll _ hT).resolve_right hn
  exact (Finset.disjoint_left.mp (registered_lane_catalogues_disjoint L offers
    (fun T hTo=>hHost T ((hOffer T).mp hTo)) hbNe)) hTE hTA

end
end JSP960.TrueFourCycle

