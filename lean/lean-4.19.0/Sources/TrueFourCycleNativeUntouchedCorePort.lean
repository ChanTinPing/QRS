module

public import TrueFourCycleNativePrefixLane
public import TrueFourCycleLaneDisjoint
@[expose] public section

/-! Unread physical types at untouched preplanted ports. In particular
a merely eager read would have made a genuine past contact: the old
focus and the requested core resource jointly reveal all three labels.
This gives the exact first-generation no-read condition. No claim is
made about an external future resource whose endpoints are not yet
registered at the cut. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 1300000 in
theorem actual_clean_eager_read_belongs_to_touched_registered_lane
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hClean : extraSnapshot P seed seen xs=∅) :
    let hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
    let L := h.birthLog P hHost hCanon hSeed
    ∀ c o,Action.read c o∈xs → ¬faceEdges (P.kind o)⊆seed →
      ∃ a,oldTouchedConePort P seed roots xs a ∧ P.kind o∈registeredLaneCatalog L offers a := by
  classical
  intro hSeed L c o ho hn
  let F := birthLogBoundaryForest L (L.repairMarks offers)
  have hEx : L.extra=∅ := (h.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hClean
  have hF : F.core=seed := birthLogBoundaryForest_of_empty_extra_core L offers hEx
  have ht := (h.read_focus_known_at_end P ho).1
  obtain ⟨e,he,heT⟩ := (P.sound c o ht).2.2
  have hTy := (P.sound c o ht).1
  have heOrd : e∈L.ordinary∪L.extra :=
    actual_registered_focus_at_read P h hHost hCanon seed hSeed ho he
  have eNode : e∈F.nodes := by
    change e∈within L.enrolled L.host
    rw [←L.enrolled_partition]
    exact heOrd
  have hP := (actual_clean_prefix_eager_reads_stay_at_touched_ports P hHost h hc hCanon hAll
    hRoots offers hOffer hClean).1 c o ho
  have hO : oldTouchedConePort P seed roots xs (F.nearestCore e) := by
    rcases hP with hR|⟨a,ha,hOwn⟩
    · have heC : e∈F.core := hF.symm ▸ hR.focus_core h hRoots he
      rw [F.nearestCore_identity heC]
      exact ⟨c,hR,he⟩
    · exact (hOwn e he).2.symm ▸ ha
  refine ⟨F.nearestCore e,hO,?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨hOffer _ hTy,?_,fun h=>hn (hF ▸ h),e,eNode,mem_faceEdges.mpr heT,rfl⟩
  exact (preplanted_enabled_or_inside P seed seen hHost hAll _ hTy).resolve_right hn

set_option maxHeartbeats 1300000 in
theorem actual_clean_untouched_core_port_types_unread
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers : Finset Offer) (hOffer : ∀ T,T∈offers ↔ T∈os)
    (hClean : extraSnapshot P seed seen xs=∅)
    (a : Edge) (ha : a∈seed) (hUnt : ¬oldTouchedConePort P seed roots xs a)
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
  intro c o ho he
  obtain ⟨b,hb,hTB⟩ := actual_clean_eager_read_belongs_to_touched_registered_lane
    P hHost h hc hCanon hAll hRoots offers (fun T=> (hOffer T).mpr) hClean c o ho (he.symm ▸ hn)
  have hBA : b ≠ a := fun h=>hUnt (h ▸ hb)
  exact (Finset.disjoint_left.mp (registered_lane_catalogues_disjoint L offers
    (fun T hTo=>hHost T ((hOffer T).mp hTo)) hBA)) hTB (he.symm ▸ hTA)

end
end JSP960.TrueFourCycle

