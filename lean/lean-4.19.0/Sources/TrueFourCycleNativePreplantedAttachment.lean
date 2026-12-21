module

public import TrueFourCycleBirthAttachments
public import TrueFourCyclePreplantedCleanNoReturn
@[expose] public section

/-! Literal lane geometry for the clean preplanted transcript.
Every actually entered off-core triangle and both of its new
resource branches have one attachment to the named core. Eager
reads are not used as vertex enrollments. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem birthLogBoundaryForest_of_empty_extra_core
    {m : ℕ} (L : BirthLog m) (offers : Finset Offer) (hEx : L.extra=∅) :
    (birthLogBoundaryForest L (L.repairMarks offers)).core=L.seed := by
  classical
  have hM : L.repairMarks offers=∅ := by
    apply Finset.card_eq_zero.mp
    have hS (U : Finset ℕ) : (within U L.seed).card≤L.seed.card*U.card := by
      by_cases he : U=∅
      · simp [he,within]
      · exact (Finset.card_filter_le _ _).trans
          (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)))
    have h := L.repairMarks_card offers L.seed.card hS
    rwa [hEx,Finset.card_empty,mul_zero,Nat.le_zero] at h
  simp [birthLogBoundaryForest,siblingClosedCore,sharedScaffoldEdges,siblingResources,
    BirthLog.retainedBirths,ResourceForest.retain,hM,hEx]

set_option maxHeartbeats 1400000 in
theorem clean_preplanted_entered_branches_have_one_actual_attachment
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hClean : extraSnapshot P seed seen xs=∅) :
    let hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
    let L := h.birthLog P hHost hCanon hSeed
    let F := birthLogBoundaryForest L (L.repairMarks offers)
    F.core=seed ∧
    (∀ c o, Action.invoke c o∈xs → ¬faceEdges (P.kind o)⊆seed →
      ∃ a∈seed, (∀ e∈faceEdges (P.kind o),F.nearestCore e=a) ∧
        (∀ e∈(P.data (P.next o)).focus,e∉seed ∧ F.nearestCore e=a)) ∧
    (∀ c o, Action.read c o∈xs →
      (P.data c).focus⊆seed ∨ ∃ a∈seed,∀ e∈(P.data c).focus,e∉seed ∧ F.nearestCore e=a) := by
  classical
  intro hSeed L F
  have hEx : L.extra=∅ := (h.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hClean
  have hF := birthLogBoundaryForest_of_empty_extra_core L offers hEx
  have hcSeed : F.core=seed := hF
  have hEn : L.enrolled=advance P seen xs := h.birthLog_enrolled P hHost hCanon hSeed
  have hPure := preplanted_clean_caller_core_or_outside P hHost h hc hCanon hAll hRoots offers hOffer hClean
  have hOutside (c : C) (o : O) (ho : Action.invoke c o∈xs) (hn : ¬faceEdges (P.kind o)⊆seed) :
      ∃ a∈seed, (∀ e∈faceEdges (P.kind o),F.nearestCore e=a) ∧
       (∀ e∈(P.data (P.next o)).focus,e∉seed ∧ F.nearestCore e=a) := by
    obtain ⟨hCat,hKnown⟩ := h.invoked_face_known P ho
    have ht := (P.sound c o hCat).1
    have hAd : L.asEnrollment.admitted (P.kind o) := by
      refine ⟨L.known_face_registered _ (hHost _ ht) (hEn.symm ▸ hKnown),?_⟩
      exact (preplanted_enabled_or_inside P seed seen hHost hAll _ ht).resolve_right hn
    have hSplit := admitted_face_core_or_single_lane L offers (hOffer _ ht) hAd
    change faceEdges (P.kind o)⊆F.core ∨ ∃ a∈F.core,∀ e∈faceEdges (P.kind o),F.nearestCore e=a at hSplit
    obtain ⟨a,ha,hAll⟩ := hSplit.resolve_left (fun h=>hn (hcSeed ▸ h))
    exact ⟨a,hcSeed ▸ ha,hAll,fun e he=>
      ⟨hPure.2.2.2.1 c o ho hn e he,hAll e (Finset.mem_sdiff.mp (P.childFocus c o hCat ▸ he)).1⟩⟩
  refine ⟨hcSeed,hOutside,?_⟩
  let Good (c : C) := (P.data c).focus⊆seed ∨ ∃ a∈seed,∀ e∈(P.data c).focus,e∉seed ∧ F.nearestCore e=a
  apply (hc.good_callers (G:=Good) _ _).1
  · exact ⟨fun c hc=>Or.inl (hRoots c hc),by simp⟩
  · intro c o ho _
    by_cases hIn : faceEdges (P.kind o)⊆seed
    · have hC := (h.invoked_face_known P ho).1
      exact Or.inl (fun e he=>hIn (Finset.mem_sdiff.mp (P.childFocus c o hC ▸ he)).1)
    · obtain ⟨a,ha,_,hA⟩ := hOutside c o ho hIn
      exact Or.inr ⟨a,ha,hA⟩

end
end JSP960.TrueFourCycle

