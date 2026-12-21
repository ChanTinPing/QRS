module

public import TrueFourCycleNativeUnifiedAugmentedChart
@[expose] public section

/-! The arbitrary mark callback in the augmented code can be taken
to be a fixed finite set of genuinely selected resource endpoints,
intersected only with the actual ordinary birth record at the cut.
No clock probability or fictitious invocation is used. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

variable {O C : Type*} {g : Graph} {os : List Offer}

def ordinaryPhysicalSnapshot (P : Presentation O C g os) (seed : Finset Edge)
    (seen : Finset ℕ) (p : List (Action C O)) : Finset Edge :=
  seed∪listedBirthEdges (firstIntroductions seen (timelineVisits P p))

theorem ordinary_physical_snapshot_mono
    (P : Presentation O C g os) (seed : Finset Edge) (seen : Finset ℕ)
    {p q : List (Action C O)} (hP : p<+:q) :
    ordinaryPhysicalSnapshot P seed seen p⊆ordinaryPhysicalSnapshot P seed seen q := by
  obtain ⟨tail,rfl⟩ := hP
  unfold ordinaryPhysicalSnapshot
  rw [timelineVisits_append,firstIntroductions_append]
  apply Finset.union_subset_union (fun _ h=>h)
  intro f hf
  obtain ⟨v,hv,b,hE⟩ := mem_listedBirthEdges.mp hf
  exact mem_listedBirthEdges.mpr ⟨v,List.mem_append_left _ hv,b,hE⟩

theorem actual_ordinary_physical_snapshot_eq_birth_log
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (seed : Finset Edge) (seen : Finset ℕ) (p : List (Action C O))
    (h : Chronology P seen p)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset) :
    ordinaryPhysicalSnapshot P seed seen p=(h.birthLog P hHost hCanon hSeed).ordinary := by
  unfold ordinaryPhysicalSnapshot BirthLog.ordinary
  congr 1
  let H := h.invoked_legal P hHost
  ext e
  rw [mem_listedBirthEdges]
  exact (IntroductionTrace.mem_birthResources_iff H.first_legal hCanon hSeed e).symm

def availablePhysicalCutMarks (P : Presentation O C g os) (seed : Finset Edge)
    (seen : Finset ℕ) (M : Finset Edge) (p : List (Action C O)) : Finset Edge :=
  M∩ordinaryPhysicalSnapshot P seed seen p

theorem available_physical_cut_marks_valid
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (seed : Finset Edge) (seen : Finset ℕ) (M : Finset Edge) (p : List (Action C O))
    (h : Chronology P seen p) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset) :
    (availablePhysicalCutMarks P seed seen M p).card≤M.card ∧
      availablePhysicalCutMarks P seed seen M p⊆(h.birthLog P hHost hCanon hSeed).ordinary := by
  rw [←actual_ordinary_physical_snapshot_eq_birth_log P hHost seed seen p h hCanon hSeed]
  exact ⟨Finset.card_le_card Finset.inter_subset_left,Finset.inter_subset_right⟩

theorem available_physical_cut_marks_retain_earlier_endpoints
    (P : Presentation O C g os) (seed : Finset Edge) (seen : Finset ℕ)
    (M : Finset Edge) {old boundary : List (Action C O)} (h : old<+:boundary)
    (hM : M⊆ordinaryPhysicalSnapshot P seed seen old) :
    availablePhysicalCutMarks P seed seen M boundary=M := by
  exact Finset.inter_eq_left.mpr (hM.trans (ordinary_physical_snapshot_mono P seed seen h))

end
end JSP960.TrueFourCycle

