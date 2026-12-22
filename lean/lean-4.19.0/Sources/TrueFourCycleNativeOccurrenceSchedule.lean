module

public import TrueFourCycleNativeActualEffectiveBrace
@[expose] public section

/-! A fixed equality code on retained occurrences determines all
backwards copy pointers. The roster does not depend on the clock
sample or on the as-yet unknown labels of fresh ordinary gates.
Every unknown equality class is opened exactly once. -/
namespace JSP960.TrueFourCycle
noncomputable section
variable {A K : Type*} [DecidableEq K]

def occurrenceScheduleSlot (name : K→Option A) (back : List K)
    (k : K) : RecordedSuffixSlot A :=
  if k∈back then .reopen (back.idxOf k) else
    match name k with | none=>.new | some a=>.fixed a

def occurrenceSchedule (name : K→Option A) : List K→List K→List (RecordedSuffixSlot A)
  | _,[]=>[]
  | back,k::ks=>occurrenceScheduleSlot name back k :: occurrenceSchedule name (k::back) ks

def respectsLiveOpening [DecidableEq A] (name : K→Option A) (value : K→A) (row : List A→Finset A) :
    List K→List K→Prop
  | _,[]=>True
  | back,k::ks=>
    (k∉back→name k=none→value k∈row (back.map value)) ∧ respectsLiveOpening name value row (k::back) ks

theorem compiled_occurrences_respect_recorded_suffix [DecidableEq A]
    (name : K→Option A) (value : K→A) (row : List A→Finset A)
    (hName : ∀ k a,name k=some a→value k=a)
    (back code : List K) (hOpen : respectsLiveOpening name value row back code) :
    code.map value∈recordedSuffixWords row (back.map value) (occurrenceSchedule name back code) := by
  induction code generalizing back with
  | nil => simp [occurrenceSchedule,recordedSuffixWords]
  | cons k ks ih =>
    rw [List.map_cons,occurrenceSchedule,mem_recordedSuffixWords_iff]
    have hMore := (mem_recordedSuffixWords_iff _ _ _ _).mp (ih (k::back) hOpen.2)
    refine ⟨?_,hMore⟩
    by_cases h : k∈back
    · rw [occurrenceScheduleSlot,ite_eq_left h,exact_reopen_slot]
      rw [List.getElem?_map,List.getElem?_idxOf h]
      rfl
    · rw [occurrenceScheduleSlot,ite_eq_right h]
      cases hh : name k with
      | none => exact hOpen.1 h hh
      | some a => exact Finset.mem_singleton.mpr (hName k a hh)

set_option maxHeartbeats 1700000 in
theorem occurrence_schedule_new_count_exact
    (name : K→Option A) (back code : List K) :
    recordedNewCount (occurrenceSchedule name back code)=
      ((code.toFinset\back.toFinset).filter (fun k=>(name k).isNone)).card := by
  classical
  induction code generalizing back with
  | nil => simp [occurrenceSchedule,recordedNewCount]
  | cons k ks ih =>
    let S := ((ks.toFinset\(k::back).toFinset).filter fun k=>(name k).isNone)
    have hS : k∉S := by simp [S]
    have hTail : recordedNewCount (occurrenceSchedule name (k::back) ks)=S.card := ih _
    by_cases hk : k∈back
    · have hEq : (((k::ks).toFinset\back.toFinset).filter fun k=>(name k).isNone)=S := by
        ext j
        by_cases h : j=k
        · subst j; simp [S,hk]
        · simp [S,h]
      rw [hEq,occurrenceSchedule,occurrenceScheduleSlot,ite_eq_left hk]
      simpa [recordedNewCount,RecordedSuffixSlot.isNew] using hTail
    · cases hN : name k with
      | none =>
        have hEq : (((k::ks).toFinset\back.toFinset).filter fun k=>(name k).isNone)=insert k S := by
          ext j
          by_cases h : j=k
          · subst j; simp [S,hk,hN]
          · simp [S,h]
        rw [hEq,Finset.card_insert_of_notMem hS,occurrenceSchedule,occurrenceScheduleSlot,ite_eq_right hk,hN]
        have hNew : RecordedSuffixSlot.isNew (.new : RecordedSuffixSlot A) = true := rfl
        simpa only [recordedNewCount, List.filter_cons_of_pos hNew, List.length_cons] using
          congrArg (fun n : ℕ => n + 1) hTail
      | some a =>
        have hEq : (((k::ks).toFinset\back.toFinset).filter fun k=>(name k).isNone)=S := by
          ext j
          by_cases h : j=k
          · subst j; simp [S,hk,hN]
          · simp [S,h]
        rw [hEq,occurrenceSchedule,occurrenceScheduleSlot,ite_eq_right hk,hN]
        simpa [recordedNewCount,RecordedSuffixSlot.isNew] using hTail

theorem compiled_occurrences_opening_count [DecidableEq A]
    (name : K→Option A) (row : List A→Finset A) (D : ℕ)
    (hRows : ∀ back,(row back).card≤D)
    (value : K→A) (back code : List K) :
    (recordedSuffixWords row (back.map value) (occurrenceSchedule name back code)).card≤
      D^(((code.toFinset\back.toFinset).filter fun k=>(name k).isNone).card) := by
  rw [←occurrence_schedule_new_count_exact]
  exact recorded_suffix_opening_count row D hRows _ _

end
end JSP960.TrueFourCycle

