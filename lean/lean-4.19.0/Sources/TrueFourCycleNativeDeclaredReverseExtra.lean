module

public import TrueFourCycleNativeActualTetraReplay
public import TrueFourCycleInducedExcessCompare
@[expose] public section

/-! Reverse charge on the unchanged actual chronology. If the
declared labels really have all appeared, a clean preplant gives
the exact original extra count (not just an upper bound) and
forces every original extra to lie in the declared core. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 12000000 in
theorem clean_preplant_reverse_exact_real_extra
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {seed core : Finset Edge} {seen ext : Finset ℕ} {full : List (Action C O)}
    (h : Chronology P seen full) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset)
    (hCore : core⊆within (seen∪ext) g.toFinset)
    (hKnown : ext⊆advance P seen full)
    (hClean : extraSnapshot P core (seen∪ext) full=∅) :
    (extraSnapshot P seed seen full)⊆core ∧
      (extraSnapshot P seed seen full).card+seed.card+2*(seen∪ext).card =
        core.card+2*seen.card := by
  classical
  let h' := actual_chronology_enlarge_initial_seen P h ext
  let A := h.birthLog P hHost hCanon hSeed
  let B := h'.birthLog P hHost hCanon hCore
  have hAdv : advance P (seen∪ext) full=advance P seen full := by
    rw [actual_advance_union_start,Finset.union_eq_left.mpr hKnown]
  have hEn : B.enrolled=A.enrolled := by
    have hA := h.birthLog_enrolled P hHost hCanon hSeed
    have hB := h'.birthLog_enrolled P hHost hCanon hCore
    exact hB.trans (hAdv.trans hA.symm)
  have hX := h.extraSnapshot_eq P hHost hCanon hSeed
  have hY := h'.extraSnapshot_eq P hHost hCanon hCore
  change extraSnapshot P core (seen∪ext) full=B.extra at hY
  have hZero : B.extra=∅ := hY.symm.trans hClean
  constructor
  · intro e he
    change e∈within (advance P seen full) g.toFinset \
      (seed∪listedBirthEdges (firstIntroductions seen (timelineVisits P full))) at he
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp he
    have hOld : e∉listedBirthEdges (firstIntroductions seen (timelineVisits P full)) :=
      fun hef=>h2 (Finset.mem_union_right _ hef)
    have hPlant : within (advance P (seen∪ext) full) g.toFinset⊆
        core∪listedBirthEdges (firstIntroductions (seen∪ext) (timelineVisits P full)) :=
      Finset.sdiff_eq_empty_iff_subset.mp hClean
    rcases Finset.mem_union.mp (hPlant (hAdv.symm ▸ h1)) with hE|hE
    · exact hE
    · rw [firstIntroductions_union_filter] at hE
      obtain ⟨v,hV,c,hEq⟩ := mem_listedBirthEdges.mp hE
      exact (hOld (mem_listedBirthEdges.mpr ⟨v,(List.mem_filter.mp hV).1,c,hEq⟩)).elim
  · have hA := birth_induced_excess_exact A
    have hB := birth_induced_excess_exact B
    have hN := enrolled_birth_labels_exact A
    have hM := enrolled_birth_labels_exact B
    have hs := congrArg Finset.card hEn
    have hSame : within B.enrolled B.host=within A.enrolled A.host := by
      have hg : B.host=A.host := rfl
      rw [hEn,hg]
    rw [hSame,hA,hZero,Finset.card_empty] at hB
    rw [hN,hM] at hs
    change extraSnapshot P seed seen full=A.extra at hX
    rw [hX]
    change A.extra.card+A.seed.card+2*B.initial.card=B.seed.card+2*A.initial.card
    omega

end
end JSP960.TrueFourCycle

