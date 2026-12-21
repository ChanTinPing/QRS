module

public import TrueFourCycleNativeOccurrenceSchedule
public import TrueFourCycleNativeVariableOldCalls
@[expose] public section

/-! Exclude the bounded set of retained *outgoing* gates at
ambiguous stems, not the potentially long common private prefixes.
After this exclusion a tagged paid row has only one outgoing
gate, so same-stem competition rows are never multiplied twice. -/
namespace JSP960.TrueFourCycle
noncomputable section
variable {A R K : Type*} [Fintype K]

def wordStem (W : K→R×List A) (i : K) (d : ℕ) : R×List A :=
  ((W i).1,(W i).2.take d)

def boundedStemBranchGates (W : K→R×List A) : Finset (R×List A) := by
  classical
  exact Finset.univ.image (fun ij : K×K=>
    wordStem W ij.1 (commonPrivatePrefixLength (W ij.1).2 (W ij.2).2+1))

theorem bounded_stem_branch_gates_card (W : K→R×List A) :
    (boundedStemBranchGates W).card≤(Fintype.card K)^2 := by
  classical
  unfold boundedStemBranchGates
  exact (Finset.card_image_le).trans (by simp [Fintype.card_prod,pow_two])

theorem coincident_word_stems_with_different_next_are_branch_gates
    (W : K→R×List A) (i j : K) (d e : ℕ)
    (hD : d<(W i).2.length) (hE : e<(W j).2.length)
    (hStem : wordStem W i d=wordStem W j e)
    (hFork : wordStem W i (d+1)≠wordStem W j (e+1)) :
    wordStem W i (d+1)∈boundedStemBranchGates W := by
  classical
  change ((W i).1,(W i).2.take d)=((W j).1,(W j).2.take e) at hStem
  obtain ⟨hTag,hW⟩ := Prod.mk.inj hStem
  have hL : d=e := by
    simpa only [List.length_take,min_eq_left hD.le,min_eq_left hE.le] using congrArg List.length hW
  subst e
  have hC : d≤commonPrivatePrefixLength (W i).2 (W j).2 :=
    (private_prefix_equal_iff_le _ _ hD.le hE.le).mp hW
  have hStrict : ¬d+1≤commonPrivatePrefixLength (W i).2 (W j).2 := by
    intro h
    apply hFork
    exact Prod.ext hTag ((private_prefix_equal_iff_le _ _ hD hE).mpr h)
  have hEq : commonPrivatePrefixLength (W i).2 (W j).2=d := by omega
  apply Finset.mem_image.mpr
  exact ⟨(i,j),Finset.mem_univ _,by rw [hEq]⟩

theorem unbranched_retained_gate_identified_by_stem
    (W : K→R×List A) (i j : K) (d e : ℕ)
    (hD : d<(W i).2.length) (hE : e<(W j).2.length)
    (hSkip : wordStem W i (d+1)∉boundedStemBranchGates W)
    (hStem : wordStem W i d=wordStem W j e) :
    wordStem W i (d+1)=wordStem W j (e+1) := by
  by_contra h
  exact hSkip (coincident_word_stems_with_different_next_are_branch_gates W i j d e hD hE hStem h)

end
end JSP960.TrueFourCycle

