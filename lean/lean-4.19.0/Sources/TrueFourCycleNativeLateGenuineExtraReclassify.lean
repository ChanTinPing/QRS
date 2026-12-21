module

public import TrueFourCycleNativeLateGenuineAbsorbedReplay
@[expose] public section

/-! Exact same-history extra accounting for a preplant. In particular
a genuine second extra is counted only when the alleged first extra
really occurs in the unchanged history and when roots promoted by the
preplant bring both of their original birth edges. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

def omittedPhysicalBirthEdges (P : Presentation O C g os)
    (seen ext : Finset ℕ) (xs : List (Action C O)) : Finset Edge :=
  listedBirthEdges ((firstIntroductions seen (timelineVisits P xs)).filter (fun v=>v.third∈ext))

def keptPhysicalBirthEdges (P : Presentation O C g os)
    (seen ext : Finset ℕ) (xs : List (Action C O)) : Finset Edge :=
  listedBirthEdges ((firstIntroductions seen (timelineVisits P xs)).filter (fun v=>v.third∉ext))

theorem actual_preplant_extra_exact_reclassification
    (P : Presentation O C g os) (seen ext : Finset ℕ) (xs : List (Action C O))
    (seed seed' : Finset Edge) (hSeed : seed⊆seed') (hKnown : ext⊆advance P seen xs) :
    extraSnapshot P seed' (seen∪ext) xs =
      (extraSnapshot P seed seen xs \ seed') ∪
      ((within (advance P seen xs) g.toFinset ∩ omittedPhysicalBirthEdges P seen ext xs) \
        (seed' ∪ keptPhysicalBirthEdges P seen ext xs)) := by
  classical
  have hAdv : advance P (seen∪ext) xs=advance P seen xs := by
    rw [actual_advance_union_start,Finset.union_eq_left.mpr hKnown]
  have hBirth : listedBirthEdges (firstIntroductions seen (timelineVisits P xs)) =
      omittedPhysicalBirthEdges P seen ext xs ∪ keptPhysicalBirthEdges P seen ext xs := by
    ext e
    constructor
    · intro he
      obtain ⟨v,hv,b,hvE⟩ := mem_listedBirthEdges.mp he
      by_cases hV : v.third∈ext
      · exact Finset.mem_union_left _ (mem_listedBirthEdges.mpr
           ⟨v,List.mem_filter.mpr ⟨hv,decide_eq_true hV⟩,b,hvE⟩)
      · exact Finset.mem_union_right _ (mem_listedBirthEdges.mpr
           ⟨v,List.mem_filter.mpr ⟨hv,decide_eq_true hV⟩,b,hvE⟩)
    · intro he
      rcases Finset.mem_union.mp he with h|h <;>
        obtain ⟨v,hv,b,hvE⟩ := mem_listedBirthEdges.mp h <;>
        exact mem_listedBirthEdges.mpr ⟨v,(List.mem_filter.mp hv).1,b,hvE⟩
  simp only [extraSnapshot,hAdv,firstIntroductions_union_filter,hBirth]
  change within (advance P seen xs) g.toFinset \ (seed' ∪ keptPhysicalBirthEdges P seen ext xs)=_
  ext e
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
  have hS : e∈seed → e∈seed' := fun he=>hSeed he
  tauto

theorem actual_preplant_extra_eq_old_sdiff_of_birth_coverage
    (P : Presentation O C g os) (seen ext : Finset ℕ) (xs : List (Action C O))
    (seed seed' : Finset Edge) (hSeed : seed⊆seed') (hKnown : ext⊆advance P seen xs)
    (hCover : omittedPhysicalBirthEdges P seen ext xs⊆seed') :
    extraSnapshot P seed' (seen∪ext) xs=extraSnapshot P seed seen xs \ seed' := by
  rw [actual_preplant_extra_exact_reclassification P seen ext xs seed seed' hSeed hKnown]
  have hx : ((within (advance P seen xs) g.toFinset ∩ omittedPhysicalBirthEdges P seen ext xs) \
      (seed' ∪ keptPhysicalBirthEdges P seen ext xs))=∅ := by
    apply Finset.sdiff_eq_empty_iff_subset.mpr
    exact Finset.inter_subset_right.trans (hCover.trans Finset.subset_union_left)
  rw [hx,Finset.union_empty]

theorem genuine_preplant_rejection_needs_two_original_extras
    (P : Presentation O C g os) (seen ext : Finset ℕ) (xs : List (Action C O))
    (seed seed' : Finset Edge) (hSeed : seed⊆seed') (hKnown : ext⊆advance P seen xs)
    (hCover : omittedPhysicalBirthEdges P seen ext xs⊆seed')
    (e₀ : Edge) (hIn : e₀∈seed')
    (hFail : extraSnapshot P seed' (seen∪ext) xs≠∅) :
    ∃ e₁∈extraSnapshot P seed seen xs,e₁∉seed' ∧ e₁≠e₀ := by
  rw [actual_preplant_extra_eq_old_sdiff_of_birth_coverage P seen ext xs seed seed' hSeed hKnown hCover] at hFail
  obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr hFail
  obtain ⟨he,hNot⟩ := Finset.mem_sdiff.mp he
  have hne : e≠e₀ := fun h=>hNot (h.symm ▸ hIn)
  exact ⟨e,he,hNot,hne⟩

theorem genuine_preplant_rejection_two_original_extras_card
    (P : Presentation O C g os) (seen ext : Finset ℕ) (xs : List (Action C O))
    (seed seed' : Finset Edge) (hSeed : seed⊆seed') (hKnown : ext⊆advance P seen xs)
    (hCover : omittedPhysicalBirthEdges P seen ext xs⊆seed')
    (e₀ : Edge) (hFirst : e₀∈extraSnapshot P seed seen xs) (hIn : e₀∈seed')
    (hFail : extraSnapshot P seed' (seen∪ext) xs≠∅) :
    2≤(extraSnapshot P seed seen xs).card := by
  obtain ⟨e,he,_,hne⟩ :=
    genuine_preplant_rejection_needs_two_original_extras P seen ext xs seed seed' hSeed hKnown
      hCover e₀ hIn hFail
  exact Finset.one_lt_card.mpr ⟨e,he,e₀,hFirst,hne⟩

end
end JSP960.TrueFourCycle

