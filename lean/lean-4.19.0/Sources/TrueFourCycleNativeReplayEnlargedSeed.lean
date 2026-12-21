module

public import TrueFourCycleNativeInducedRetainedCore
public import BookJointSurvivalExtraMonotone
@[expose] public section

/-! Move a fixed collection of old first births into the geometric
seed and replay exactly the same chronological actions. No new
ordinary edge is lost or created; the first-birth list loses
precisely the selected labels. Thus cleanliness survives without
conditioning on a different true trajectory. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

theorem firstIntroductions_union_filter (seen extra : Finset ℕ) (ls : List PivotVisit) :
    firstIntroductions (seen∪extra) ls =
      (firstIntroductions seen ls).filter (fun v=>decide (v.third∉extra)) := by
  induction ls generalizing seen with
  | nil => rfl
  | cons v ls ih =>
    have hh := ih (insert v.third seen)
    rw [Finset.insert_union] at hh
    by_cases hs : v.third∈seen <;> by_cases he : v.third∈extra
    · simpa [firstIntroductions,hs,he] using ih seen
    · simpa [firstIntroductions,hs,he] using ih seen
    · have hEq : insert v.third (seen∪extra)=seen∪extra :=
        Finset.insert_eq_of_mem (Finset.mem_union_right seen he)
      rw [hEq] at hh
      simpa [firstIntroductions,hs,he,hEq] using hh
    · simp [firstIntroductions,hs,he,hh]

variable {O C : Type*} {g : Graph} {os : List Offer}

theorem actual_advance_union_start (P : Presentation O C g os)
    (seen ext : Finset ℕ) (xs : List (Action C O)) :
    advance P (seen∪ext) xs=advance P seen xs∪ext := by
  induction xs generalizing seen with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp only [advance_cons,stepSeen_read,stepSeen_invoke,←Finset.insert_union,ih]

theorem actual_chronology_enlarge_initial_seen (P : Presentation O C g os)
    {seen : Finset ℕ} {xs : List (Action C O)} (h : Chronology P seen xs)
    (ext : Finset ℕ) : Chronology P (seen∪ext) xs := by
  induction h with
  | nil _ => exact .nil _
  | @next seen a as c o hw hCat hSeen hTail ih =>
    apply Chronology.next hw hCat ?_ ?_
    · intro e he
      obtain ⟨h₁,h₂⟩ := hSeen e he
      exact ⟨Finset.mem_union_left _ h₁,Finset.mem_union_left _ h₂⟩
    · cases a <;> simpa only [stepSeen_read,stepSeen_invoke,Finset.insert_union] using ih

theorem actual_clean_replay_with_selected_labels_preplanted
    (P : Presentation O C g os)
    (seen ext : Finset ℕ) (xs : List (Action C O))
    (seed seed' : Finset Edge) (hSeed : seed⊆seed')
    (hKnown : ext⊆advance P seen xs)
    (hCover : ∀ v∈firstIntroductions seen (timelineVisits P xs),v.third∈ext →
        ∀ b : Bool,edge v.third (v.pivot b)∈seed')
    (hClean : extraSnapshot P seed seen xs=∅) :
    extraSnapshot P seed' (seen∪ext) xs=∅ := by
  classical
  have hAll : within (advance P seen xs) g.toFinset⊆
      seed∪listedBirthEdges (firstIntroductions seen (timelineVisits P xs)) := by
    exact Finset.sdiff_eq_empty_iff_subset.mp hClean
  have hAdv : advance P (seen∪ext) xs=advance P seen xs := by
    rw [actual_advance_union_start,Finset.union_eq_left.mpr hKnown]
  apply Finset.sdiff_eq_empty_iff_subset.mpr
  rw [hAdv,firstIntroductions_union_filter]
  intro e he
  rcases Finset.mem_union.mp (hAll he) with heSeed|heBorn
  · exact Finset.mem_union_left _ (hSeed heSeed)
  · obtain ⟨v,hv,b,hvE⟩ := mem_listedBirthEdges.mp heBorn
    by_cases hE : v.third∈ext
    · exact Finset.mem_union_left _ (hvE ▸ hCover v hv hE b)
    · exact Finset.mem_union_right _
        (mem_listedBirthEdges.mpr ⟨v,List.mem_filter.mpr ⟨hv,decide_eq_true hE⟩,b,hvE⟩)

end
end JSP960.TrueFourCycle

