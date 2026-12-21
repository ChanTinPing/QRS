module

public import TrueFourCycleEffectiveNativeMarkOrder
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
noncomputable section

def SeparatedEffectivePath.probeTape {L : ℕ} (P : SeparatedEffectivePath L) : EffectiveProbeTape L :=
  (P.factorMarks,Sum.elim P.spokeDeaths P.sideDeaths)

theorem effective_left_earlier_probe_exact {L : ℕ} (P : SeparatedEffectivePath L) (t : ℝ) (j : Fin L) :
    effectiveEarlierProbeMark P.leftSteps t j.val (by simp [SeparatedEffectivePath.leftSteps])=
      effectivePreviousFinMark P.factorMarks t j := by
  unfold effectiveEarlierProbeMark effectivePreviousFinMark
  by_cases h0 : j.val=0
  · simp [h0]
  · simp [h0,SeparatedEffectivePath.leftSteps,List.getElem_ofFn]

theorem effective_left_prefix_fin_constraints {L k : ℕ} (hk : k≤L)
    (P : SeparatedEffectivePath L) (t : ℝ) :
    effectiveNativeProbePrefix P.leftSteps t k=true ↔
      EffectiveOrderedMarkPrefix P.factorMarks k t ∧
        ∀ j : Fin L,j.val<k→P.factorMarks j < P.spokeDeaths j.succ ∧ P.factorMarks j < P.sideDeaths j := by
  have hk' : k≤P.leftSteps.length := by simpa [SeparatedEffectivePath.leftSteps] using hk
  rw [effective_native_prefix_local_constraints _ _ _ hk',effective_ordered_mark_prefix_iff_local]
  have hStep (j : Fin L) (hj : j.val<k) :
      (P.leftSteps[j.val]'(hj.trans_le hk')).eligible
        (effectiveEarlierProbeMark P.leftSteps t j.val (hj.trans_le hk'))=true ↔
        P.factorMarks j < effectivePreviousFinMark P.factorMarks t j ∧
          P.factorMarks j < P.spokeDeaths j.succ ∧ P.factorMarks j < P.sideDeaths j := by
    rw [effective_left_earlier_probe_exact P t j]
    simp [SeparatedEffectivePath.leftSteps,List.getElem_ofFn,EffectivePathStep.eligible]
  constructor
  · intro H
    refine ⟨fun j hj=>((hStep j hj).mp (H j.val hj)).1,
      fun j hj=>((hStep j hj).mp (H j.val hj)).2⟩
  · rintro ⟨H,K⟩ i hi
    let j : Fin L := ⟨i,hi.trans_le hk⟩
    exact (hStep j hi).mpr ⟨H j hi,K j hi⟩

theorem effective_left_probe_tape_iff {L k : ℕ} (hk : k≤L)
    (P : SeparatedEffectivePath L) (t : ℝ) :
    P.probeTape∈EffectiveLeftProbeEvent k t ↔
      (decide (t<P.spokeDeaths 0) && effectiveNativeProbePrefix P.leftSteps t k)=true := by
  rw [Bool.and_eq_true,decide_eq_true_eq,effective_left_prefix_fin_constraints hk]
  change (EffectiveOrderedMarkPrefix P.factorMarks k t ∧
    ∀ i, (Sum.elim P.spokeDeaths P.sideDeaths i)∈
      effectiveDeadlineSet (effectiveLeftDeadline P.factorMarks k t i)) ↔ _
  constructor
  · rintro ⟨hOrd,hAll⟩
    refine ⟨?_,hOrd,?_⟩
    · simpa [effectiveLeftDeadline,effectiveDeadlineSet] using hAll (Sum.inl 0)
    · intro j hj
      have j0 : j.succ.val≠0 := by simp
      have jk : j.val+1≤k := by omega
      constructor
      · simpa [effectiveLeftDeadline,effectiveDeadlineSet,j0,jk] using hAll (Sum.inl j.succ)
      · simpa [effectiveLeftDeadline,effectiveDeadlineSet,hj] using hAll (Sum.inr j)
  · rintro ⟨hRoot,hOrd,hLife⟩
    refine ⟨hOrd,fun i=>?_⟩
    cases i with
    | inr j =>
      by_cases hj : j.val<k
      · simpa [effectiveLeftDeadline,effectiveDeadlineSet,hj] using (hLife j hj).2
      · simp [effectiveLeftDeadline,effectiveDeadlineSet,hj]
    | inl i =>
      by_cases h0 : i.val=0
      · have he : i=0 := Fin.ext h0
        subst i
        simpa [effectiveLeftDeadline,effectiveDeadlineSet] using hRoot
      · by_cases hi : i.val≤k
        · let j : Fin L := ⟨i.val-1,by omega⟩
          have hj : j.val<k := by dsimp [j]; omega
          have he : j.succ=i := Fin.ext (by change i.val-1+1=i.val; omega)
          have hs : P.factorMarks j < P.spokeDeaths i := he ▸ (hLife j hj).1
          simpa [effectiveLeftDeadline,effectiveDeadlineSet,h0,hi,j] using hs
        · simp [effectiveLeftDeadline,effectiveDeadlineSet,h0,hi]

#print axioms effective_left_probe_tape_iff
end
end JSP960.TrueFourCycle
