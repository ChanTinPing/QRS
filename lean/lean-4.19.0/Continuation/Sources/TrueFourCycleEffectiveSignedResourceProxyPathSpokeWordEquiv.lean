module

public import TrueFourCycleEffectiveSharedSpokeLabelPath
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

private def spokeLeftSlot (p q : ℕ) (i : Fin (p+1)) :
    Fin (EffectiveSpokePathLength p q+1) :=
  ⟨i.val,by have := i.isLt; dsimp [EffectiveSpokePathLength]; omega⟩

private def spokeRightSlot (p q : ℕ) (i : Fin (q+1)) :
    Fin (EffectiveSpokePathLength p q+1) :=
  (⟨i.val,by have := i.isLt; dsimp [EffectiveSpokePathLength]; omega⟩ :
    Fin (EffectiveSpokePathLength p q+1)).rev

private def spokeMiddleSlot (p q : ℕ) : Fin (EffectiveSpokePathLength p q+1) :=
  ⟨p+1,by dsimp [EffectiveSpokePathLength]; omega⟩

private theorem spokeLeftSlot_zero (p q : ℕ) : spokeLeftSlot p q 0=0 := rfl
private theorem spokeRightSlot_zero (p q : ℕ) :
    spokeRightSlot p q 0=Fin.last (EffectiveSpokePathLength p q) := by
  apply Fin.ext
  simp [spokeRightSlot,Fin.val_rev]

/-- Exact reverse-arm word census. Fixing the two endpoints leaves
the two ordinary arm lists and one middle vertex, each with a
unique placement. Repetitions are allowed here and paid separately. -/
def effectiveProxySpokeWordEquiv {I : Type*} (p q : ℕ) (u v : I) :
    (Fin p→I) × (Fin q→I) × I ≃
      {P : Fin (EffectiveSpokePathLength p q+1)→I //
        P 0=u ∧ P (Fin.last (EffectiveSpokePathLength p q))=v} where
  toFun z := ⟨effectiveSpokeAssemble u v z.2.2 z.1 z.2.1,by
    constructor
    · have h : effectiveSpokeAssemble u v z.2.2 z.1 z.2.1
          (spokeLeftSlot p q 0) = effectiveConsVertex u z.1 0 :=
        effective_spoke_assemble_left u v z.2.2 z.1 z.2.1 0
      simpa only [spokeLeftSlot_zero,effectiveConsVertex_zero] using h
    · have h : effectiveSpokeAssemble u v z.2.2 z.1 z.2.1
          (spokeRightSlot p q 0) = effectiveConsVertex v z.2.1 0 :=
        effective_spoke_assemble_right u v z.2.2 z.1 z.2.1 0
      simpa only [spokeRightSlot_zero,effectiveConsVertex_zero] using h⟩
  invFun P :=
    ((fun j=>P.val (spokeLeftSlot p q j.succ)),
      (fun j=>P.val (spokeRightSlot p q j.succ)),
      P.val (spokeMiddleSlot p q))
  left_inv z := by
    apply Prod.ext
    · funext j
      exact (effective_spoke_assemble_left u v z.2.2 z.1 z.2.1 j.succ).trans
        (effectiveConsVertex_succ u z.1 j)
    · apply Prod.ext
      · funext j
        exact (effective_spoke_assemble_right u v z.2.2 z.1 z.2.1 j.succ).trans
          (effectiveConsVertex_succ v z.2.1 j)
      · exact effective_spoke_assemble_middle u v z.2.2 z.1 z.2.1
  right_inv P := by
    apply Subtype.ext
    funext i
    let x : Fin p→I := fun j=>P.val (spokeLeftSlot p q j.succ)
    let y : Fin q→I := fun j=>P.val (spokeRightSlot p q j.succ)
    let w := P.val (spokeMiddleSlot p q)
    change effectiveSpokeAssemble u v w x y i=P.val i
    by_cases hL : i.val≤p
    · let j : Fin (p+1) := ⟨i.val,by omega⟩
      have hi : spokeLeftSlot p q j=i := Fin.ext rfl
      rw [←hi]
      change effectiveSpokeAssemble u v w x y (spokeLeftSlot p q j)=P.val (spokeLeftSlot p q j)
      have h : effectiveSpokeAssemble u v w x y (spokeLeftSlot p q j)=effectiveConsVertex u x j :=
        effective_spoke_assemble_left u v w x y j
      rw [h]
      induction j using Fin.cases with
      | zero => rw [effectiveConsVertex_zero,spokeLeftSlot_zero,P.2.1]
      | succ j => rfl
    · by_cases hM : i.val=p+1
      · have hi : spokeMiddleSlot p q=i := Fin.ext hM.symm
        rw [←hi]
        exact effective_spoke_assemble_middle u v w x y
      · have hI := i.isLt
        dsimp [EffectiveSpokePathLength] at hI
        let j : Fin (q+1) := ⟨i.rev.val,by rw [Fin.val_rev]; unfold EffectiveSpokePathLength; omega⟩
        have hi : spokeRightSlot p q j=i := by
          have hj : (spokeRightSlot p q j).rev=i.rev := by
            unfold spokeRightSlot
            rw [Fin.rev_rev]
          simpa only [Fin.rev_rev] using congrArg Fin.rev hj
        rw [←hi]
        have h : effectiveSpokeAssemble u v w x y (spokeRightSlot p q j)=effectiveConsVertex v y j :=
          effective_spoke_assemble_right u v w x y j
        rw [h]
        induction j using Fin.cases with
        | zero => rw [effectiveConsVertex_zero,spokeRightSlot_zero,P.2.2]
        | succ j => rfl

#print axioms effectiveProxySpokeWordEquiv
end
end JSP960.TrueFourCycle
