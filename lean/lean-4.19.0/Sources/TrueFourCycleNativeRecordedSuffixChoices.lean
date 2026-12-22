module

public import TrueFourCycleNativePrivateReplayIdentity
@[expose] public section

/-! A repeated retained gate copies its already enumerated offer;
it is neither a fresh host label nor an independent chronologic
coordinate. Encoding an invalid backward pointer contributes zero. -/
namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section
variable {A : Type*} [DecidableEq A]

inductive RecordedSuffixSlot (A : Type*) where
  | new
  | fixed (a : A)
  | reopen (previous : ℕ)

def RecordedSuffixSlot.isNew : RecordedSuffixSlot A→Bool
  | .new => true
  | _ => false

def recordedSlotChoices (row : List A→Finset A) (back : List A) :
    RecordedSuffixSlot A→Finset A
  | .new => row back
  | .fixed a => {a}
  | .reopen i => (back[i]?).toFinset

def recordedSuffixWords (row : List A→Finset A) : List A→List (RecordedSuffixSlot A)→Finset (List A)
  | _,[] => {[]}
  | back,s::ss =>
    (recordedSlotChoices row back s).biUnion fun a=>
      (recordedSuffixWords row (a::back) ss).map ⟨List.cons a,fun _ _ h=>(List.cons.inj h).2⟩

def recordedNewCount (ss : List (RecordedSuffixSlot A)) : ℕ :=
  (ss.filter RecordedSuffixSlot.isNew).length

def respectsRecordedSuffix (row : List A→Finset A) :
    List A→List (RecordedSuffixSlot A)→List A→Prop
  | _,[],w => w=[]
  | _,_::_,[] => False
  | back,s::ss,a::w => a∈recordedSlotChoices row back s ∧ respectsRecordedSuffix row (a::back) ss w

theorem mem_recordedSuffixWords_iff (row : List A→Finset A)
    (back : List A) (ss : List (RecordedSuffixSlot A)) (w : List A) :
    w∈recordedSuffixWords row back ss ↔ respectsRecordedSuffix row back ss w := by
  induction ss generalizing back w with
  | nil => simp [recordedSuffixWords,respectsRecordedSuffix]
  | cons s ss ih =>
    cases w with
    | nil => simp [recordedSuffixWords,respectsRecordedSuffix,Finset.mem_biUnion]
    | cons a w =>
      simp only [recordedSuffixWords,respectsRecordedSuffix,Finset.mem_biUnion,Finset.mem_map]
      constructor
      · rintro ⟨z, hz, w', hw, hEq⟩
        change z :: w' = a :: w at hEq
        obtain ⟨hHead, hTail⟩ := List.cons.inj hEq
        subst z
        subst w'
        exact ⟨hz, (ih _ _).mp hw⟩
      · rintro ⟨ha, hw⟩
        exact ⟨a, ha, w, (ih _ _).mpr hw, rfl⟩

theorem recorded_suffix_opening_count (row : List A→Finset A) (D : ℕ)
    (hRow : ∀ back,(row back).card≤D) (back : List A) (ss : List (RecordedSuffixSlot A)) :
    (recordedSuffixWords row back ss).card≤D^(recordedNewCount ss) := by
  induction ss generalizing back with
  | nil => simp [recordedSuffixWords,recordedNewCount]
  | cons s ss ih =>
    let M := D^recordedNewCount ss
    have hExpand : (recordedSuffixWords row back (s::ss)).card≤
        (recordedSlotChoices row back s).card*M := by
      calc
        _ ≤ ∑ a∈recordedSlotChoices row back s,((recordedSuffixWords row (a::back) ss).map
          ⟨List.cons a,fun _ _ h=>(List.cons.inj h).2⟩).card := Finset.card_biUnion_le
        _ ≤ ∑ _a∈recordedSlotChoices row back s,M := by
          exact Finset.sum_le_sum (fun a _=>by rw [Finset.card_map]; exact ih (a::back))
        _ = _ := by simp
    cases s with
    | new =>
      have hCount : recordedNewCount (.new::ss)=recordedNewCount ss+1 := by
        have hNew : RecordedSuffixSlot.isNew (.new : RecordedSuffixSlot A) = true := rfl
        simp only [recordedNewCount, List.filter_cons_of_pos hNew, List.length_cons]
      rw [hCount,pow_succ]
      exact hExpand.trans ((Nat.mul_le_mul_right M (hRow back)).trans_eq (Nat.mul_comm _ _))
    | fixed a => simpa [recordedSlotChoices,recordedNewCount,RecordedSuffixSlot.isNew,M] using hExpand
    | reopen i =>
      have hCopy : ((back[i]?).toFinset).card≤1 := by
        cases back[i]? <;> simp
      have hI := hExpand.trans (Nat.mul_le_mul_right M hCopy)
      simpa [recordedSlotChoices,recordedNewCount,RecordedSuffixSlot.isNew,M] using hI

omit [DecidableEq A] in
/-- A repeated coordinate has a deterministic copy slot once its
first index has been fixed. The graph of sharing is paid separately
by the tagged overlap matrix, not by an extra continuation label. -/
theorem exact_reopen_slot (row : List A→Finset A) (back : List A)
    (k : ℕ) (a : A) : a∈recordedSlotChoices row back (.reopen k) ↔ back[k]?=some a := by
  simp [recordedSlotChoices,eq_comm]

end
end JSP960.TrueFourCycle

