module

public import TrueFourCycleNativeDeclaredReverseExtra
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.Actual
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem first_hit_preseen_one_increases_excess_two
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {y : ℕ}
    (h : Chronology P seen xs) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset)
    (hy : y∉seen) (hKnown : y∈advance P seen xs) :
    (extraSnapshot P seed (seen∪{y}) xs).card=(extraSnapshot P seed seen xs).card+2 := by
  classical
  let h' := actual_chronology_enlarge_initial_seen P h {y}
  have hSeed' : seed⊆within (seen∪{y}) g.toFinset := by
    intro e he
    have H := Finset.mem_filter.mp (hSeed he)
    exact Finset.mem_filter.mpr ⟨H.1,Finset.mem_union_left _ H.2.1,Finset.mem_union_left _ H.2.2⟩
  let A := h.birthLog P hHost hCanon hSeed
  let B := h'.birthLog P hHost hCanon hSeed'
  have hAdv : advance P (seen∪{y}) xs=advance P seen xs := by
    rw [actual_advance_union_start,Finset.union_eq_left.mpr]
    exact Finset.singleton_subset_iff.mpr hKnown
  have hEn : B.enrolled=A.enrolled :=
    (h'.birthLog_enrolled P hHost hCanon hSeed').trans
      (hAdv.trans (h.birthLog_enrolled P hHost hCanon hSeed).symm)
  have hXa := h.extraSnapshot_eq P hHost hCanon hSeed
  have hXb := h'.extraSnapshot_eq P hHost hCanon hSeed'
  rw [hXa,hXb]
  have hA := birth_induced_excess_exact A
  have hB := birth_induced_excess_exact B
  have hMa := enrolled_birth_labels_exact A
  have hMb := enrolled_birth_labels_exact B
  have hSame : within B.enrolled B.host=within A.enrolled A.host := by
    rw [hEn,show B.host=A.host from rfl]
  rw [hSame,hA] at hB
  have hN := congrArg Finset.card hEn
  rw [hMa,hMb] at hN
  change (seen∪{y}).card+_=seen.card+_ at hN
  have hSize : (seen∪{y}).card = seen.card+1 := by
    rw [show seen∪{y} = insert y seen by ext x; simp [or_comm], Finset.card_insert_of_not_mem hy]
  rw [hSize] at hN
  change seed.card+_+A.extra.card=seed.card+_+B.extra.card at hB
  change B.extra.card=A.extra.card+2
  omega

#print axioms first_hit_preseen_one_increases_excess_two
end
end JSP960.TrueFourCycle
