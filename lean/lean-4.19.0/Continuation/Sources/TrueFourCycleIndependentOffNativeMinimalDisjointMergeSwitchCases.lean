module

public import TrueFourCycleIndependentOffNativeMinimalDisjointArmSwitchCases
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Timestamp switch slots in the one merged physical direction
word. A switch on the right has a right-local slot (relative to
the shared exit), and gets shifted by the full left address. -/
def offNativeMinimalMergedSwitch (k l r : ℕ) (S : Option (Bool×ℕ)) : ℕ :=
  match S with
  | none => l+(r-k)
  | some (left,j) => (if left then k else l)+j

/-- Exactly two available switch births for the two arms together.
The case-specific zero/one/two switch theorems supply hLeft/hRight
on the original words, not on rerooted or sorted raw words. -/
theorem off_native_actual_merged_two_switch_plan
    (root : Edge) (V W : DegreeGateWord) (k : ℕ) (hk : k≤V.length) (hk' : k≤W.length)
    (S T : Option (Bool×ℕ))
    (hLeft : ∀ j<V.length-k,j≠0 →
      (∀ i,(S=some (true,i) ∨ T=some (true,i)) → j≠i ∧ j≠i+1) →
      ∀ b,(degreeGateOrientedWords root V)[k+j]?=some b→b.2=true)
    (hRight : ∀ j<W.length-k,j≠0 →
      (∀ i,(S=some (false,i) ∨ T=some (false,i)) → j≠i ∧ j≠i+1) →
      ∀ b,(degreeGateOrientedWords root W)[k+j]?=some b→b.2=true) :
    degreeGatePhysicalForkCode root V W k hk∈
      offNativeMinimalSixSlotPlans k (V.length-k) (W.length-k) := by
  let l := V.length
  let r := W.length
  let s := offNativeMinimalMergedSwitch k l r S
  let t := offNativeMinimalMergedSwitch k l r T
  apply off_native_minimal_plan_from_two_birth_switches _ _ _ s t
  intro p hp hpK hpL hS hS' hT hT'
  let M := degreeGatePhysicalForkMergedLabels root V W k
  have hM : p.val<M.length := by
    rw [degree_gate_fork_merge_labels_length root V W k hk]
    exact p.isLt
  let z := M[p.val]'hM
  have hAt : M[p.val]?=some z := List.getElem?_eq_getElem hM
  change z.2=true
  have hLen : k+(V.length-k)=V.length := Nat.add_sub_of_le hk
  have hpL' : p.val≠V.length := fun h=>hpL (h.trans hLen.symm)
  have hMerge : M=degreeGateOrientedWords root V++(degreeGateOrientedWords root W).drop k := rfl
  rw [hMerge] at hAt
  by_cases hSide : p.val<V.length
  · let j := p.val-k
    have hIndex : k+j=p.val := by omega
    have hJ : j<V.length-k := by omega
    have hJ0 : j≠0 := by omega
    rw [List.getElem?_append_left (by simpa using hSide),←hIndex] at hAt
    apply hLeft j hJ hJ0 _ z hAt
    intro i hi
    rcases hi with hi|hi
    · have hV : s=k+i := by simp [s,offNativeMinimalMergedSwitch,hi]
      omega
    · have hV : t=k+i := by simp [t,offNativeMinimalMergedSwitch,hi]
      omega
  · let j := p.val-V.length
    have hIndex : V.length+j=p.val := by omega
    have hJ : j<W.length-k := by
      apply (add_lt_add_iff_left k).mp
      rw [Nat.add_sub_of_le hk']
      have hpLt := p.isLt
      omega
    have hJ0 : j≠0 := by omega
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hSide),
      List.getElem?_drop,degree_gate_oriented_words_length] at hAt
    apply hRight j hJ hJ0 _ z hAt
    intro i hi
    rcases hi with hi|hi
    · have hV : s=V.length+i := by simp [s,l,offNativeMinimalMergedSwitch,hi]
      omega
    · have hV : t=V.length+i := by simp [t,l,offNativeMinimalMergedSwitch,hi]
      omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
