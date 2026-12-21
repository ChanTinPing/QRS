module

public import TrueFourCycleActualFirstExtraGeometry
public import BookJointSurvivalPositivePath
@[expose] public section

/-! Every pivot of a chronological prefix ending at its *first* extra
is an ordinary parent.  This supplies the missing hypothesis of the
actual ordinary-colour construction even when the last fresh birth
exposes an additional adjacency. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Actual PhysicalInvocation
noncomputable section

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

def ordinarySnapshot (seed : Finset Edge) (seen : Finset ℕ)
    (actions : List (Action C O)) : Finset Edge :=
  seed ∪ listedBirthEdges (firstIntroductions seen (timelineVisits P actions))

theorem ordinarySnapshot_mono_append (seed : Finset Edge) (seen : Finset ℕ)
    (early late : List (Action C O)) :
    ordinarySnapshot P seed seen early ⊆ ordinarySnapshot P seed seen (early++late) := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · exact Finset.mem_union_left _ he
  · obtain ⟨v,hv,b,hb⟩ := mem_listedBirthEdges.mp he
    apply Finset.mem_union_right
    apply mem_listedBirthEdges.mpr
    refine ⟨v,?_,b,hb⟩
    rw [timelineVisits_append,firstIntroductions_append]
    exact List.mem_append_left _ hv

theorem ordinarySnapshot_eq_birthLog (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)}
    (h : Chronology P seen xs) (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSeed : seed ⊆ within seen g.toFinset) :
    ordinarySnapshot P seed seen xs = (h.birthLog P hHost hCanon hSeed).ordinary := by
  unfold ordinarySnapshot Chronology.birthLog VisitTrace.birthLog BirthLog.ordinary
  congr 1
  ext e
  rw [mem_listedBirthEdges]
  exact (IntroductionTrace.mem_birthResources_iff
    (Chronology.invoked_legal P hHost h).first_legal hCanon hSeed e).symm

/-- At an actual entered candidate, if no extras have been enrolled
yet, its occupied focus pivot was already in the ordinary catalogue.
This is a statement about the earlier graph, not about edges discovered
at the step that exposes the first extra. -/
theorem pivot_in_ordinarySnapshot_before_first_extra
    {seed : Finset Edge} {seen : Finset ℕ} {early late : List (Action C O)} {c : C} {o : O}
    (h : Chronology P seen (early++Action.invoke c o::late))
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (h0 : extraSnapshot P seed seen early = ∅) :
    edge ((visit P c o).pivot false) ((visit P c o).pivot true) ∈
      ordinarySnapshot P seed seen early := by
  obtain ⟨ho,hCover⟩ := h.at_invoke P
  have hF := (visit_spec P ho).2
  have hg := List.mem_toFinset.mpr (P.focusInHost c _ hF)
  have hEnds := hCover _ hF
  have hCanon' := hCanon _ hg
  change (visit P c o).pivot false < (visit P c o).pivot true at hCanon'
  rw [edge_of_le hCanon'.le]
  have hU : ((visit P c o).pivot false,(visit P c o).pivot true) ∈
      within (advance P seen early) g.toFinset :=
    Finset.mem_filter.mpr ⟨hg,hEnds.1,hEnds.2⟩
  have hProp : within (advance P seen early) g.toFinset ⊆ ordinarySnapshot P seed seen early := by
    apply Finset.sdiff_eq_empty_iff_subset.mp
    exact h0
  exact hProp hU

/-- All retained birth pivots before a first-extra stop are ordinary,
including the parent of the overshooting fresh label. This follows
from the actual ordered visits, not an unconstrained rooted tree. -/
theorem chrono_birthPivots_ordinary_through_first_extra
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)}
    (h : Chronology P seen xs) (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSeed : seed ⊆ within seen g.toFinset)
    (hBefore : ∀ early late c o, xs = early++Action.invoke c o::late →
      (visit P c o).third ∉ advance P seen early → extraSnapshot P seed seen early = ∅) :
    let L := h.birthLog P hHost hCanon hSeed
    ∀ i, pivotResource L i ∈ L.ordinary := by
  dsimp only
  let L := h.birthLog P hHost hCanon hSeed
  intro i
  let v := (firstIntroductions seen (timelineVisits P xs)).get i
  have hv : v ∈ firstIntroductions seen (timelineVisits P xs) := List.get_mem _ _
  obtain ⟨early,late,c,o,he,hV,hFresh⟩ := firstIntro_actual_birth P hv
  have h1 : extraSnapshot P seed seen early = ∅ :=
    hBefore early late c o he (hV ▸ hFresh)
  have h2 := pivot_in_ordinarySnapshot_before_first_extra P
    (he ▸ h : Chronology P seen (early++Action.invoke c o::late)) hCanon h1
  have h3 := ordinarySnapshot_mono_append P seed seen early (Action.invoke c o::late) h2
  rw [← he,ordinarySnapshot_eq_birthLog P hHost h hCanon hSeed] at h3
  have h4 : pivotResource L i = edge (v.pivot false) (v.pivot true) := rfl
  rw [h4,hV]
  exact h3

end
end JSP960.TrueFourCycle
