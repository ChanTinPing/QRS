module

public import TrueFourCycleEffectiveSharedSpokeLabelPath
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix
noncomputable section

theorem effective_spoke_path_step_left {I : Type*} {p q : ℕ}
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    (u v w : I) (x : Fin p→I) (y : Fin q→I) :
    let P := effectiveSpokeAssemble u v w x y
    let hp : p≤EffectiveSpokePathLength p q := by dsimp [EffectiveSpokePathLength]; omega
    effectiveSpokeLeftStep hp (effectiveLabelPathLifetimes P m r) =
      effectiveWalkStep (effectiveLifetimeTransition m r) u x := by
  dsimp only
  funext i a
  let P := effectiveSpokeAssemble u v w x y
  let j : Fin (EffectiveSpokePathLength p q) := ⟨i.val,by
    have := i.isLt
    dsimp [EffectiveSpokePathLength]
    omega⟩
  change offLifetimeTail (m (P j.succ)) a*offLifetimeTail (r (P j.castSucc) (P j.succ)) a=_
  have h1 : P j.succ=effectiveConsVertex u x i.succ :=
    effective_spoke_assemble_left u v w x y i.succ
  have h0 : P j.castSucc=effectiveConsVertex u x i.castSucc :=
    effective_spoke_assemble_left u v w x y i.castSucc
  rw [h0,h1]
  rfl

theorem effective_spoke_path_step_right {I : Type*} {p q : ℕ}
    (m : I→Measure ℝ) (r : I→I→Measure ℝ) (hSym : ∀ i j,r i j=r j i)
    (u v w : I) (x : Fin p→I) (y : Fin q→I) :
    let P := effectiveSpokeAssemble u v w x y
    let hq : q≤EffectiveSpokePathLength p q := by dsimp [EffectiveSpokePathLength]; omega
    effectiveSpokeRightStep hq (effectiveLabelPathLifetimes P m r) =
      effectiveWalkStep (effectiveLifetimeTransition m r) v y := by
  dsimp only
  funext i a
  let L := EffectiveSpokePathLength p q
  let P := effectiveSpokeAssemble u v w x y
  let j : Fin L := ⟨i.val,by have := i.isLt; dsimp [L,EffectiveSpokePathLength]; omega⟩
  change offLifetimeTail (m (P j.succ.rev)) a *
    offLifetimeTail (r (P j.rev.castSucc) (P j.rev.succ)) a=_
  have h10 : j.rev.succ=j.castSucc.rev := by
    apply Fin.ext
    change L-(j.val+1)+1=(L+1)-(j.val+1)
    have := j.isLt
    omega
  have h20 : j.rev.castSucc=j.succ.rev := by
    apply Fin.ext
    change L-(j.val+1)=L+1-(j.val+1+1)
    omega
  have h1 : P j.succ.rev=effectiveConsVertex v y i.succ :=
    effective_spoke_assemble_right u v w x y i.succ
  have h0 : P j.castSucc.rev=effectiveConsVertex v y i.castSucc :=
    effective_spoke_assemble_right u v w x y i.castSucc
  rw [h10,h20,h0,h1,hSym (effectiveConsVertex v y i.succ) (effectiveConsVertex v y i.castSucc)]
  rfl

theorem effective_spoke_path_terminal_resources {I : Type*} {p q : ℕ}
    (m : I→Measure ℝ) (r : I→I→Measure ℝ) (hSym : ∀ i j,r i j=r j i)
    (u v w : I) (x : Fin p→I) (y : Fin q→I) :
    let L := EffectiveSpokePathLength p q
    let P := effectiveSpokeAssemble u v w x y
    let ν := effectiveLabelPathLifetimes P m r
    ν (.inl 0)=m u ∧ ν (.inl (Fin.last L))=m v ∧
      ν (.inl ⟨p+1,by dsimp [L,EffectiveSpokePathLength]; omega⟩)=m w ∧
      ν (.inr ⟨p,by dsimp [L,EffectiveSpokePathLength]; omega⟩)=r (effectiveWalkTarget u x) w ∧
      ν (.inr ⟨p+1,by dsimp [L,EffectiveSpokePathLength]; omega⟩)=r (effectiveWalkTarget v y) w := by
  dsimp only
  let L := EffectiveSpokePathLength p q
  let P := effectiveSpokeAssemble u v w x y
  have h0 : P 0=u := effective_spoke_assemble_left u v w x y 0
  have h1 : P (Fin.last L)=v := by
    simpa using effective_spoke_assemble_right u v w x y (0 : Fin (q+1))
  have hm : P ⟨p+1,by dsimp [L,EffectiveSpokePathLength]; omega⟩=w :=
    effective_spoke_assemble_middle u v w x y
  have hL : P ⟨p,by dsimp [L,EffectiveSpokePathLength]; omega⟩=effectiveWalkTarget u x := by
    rw [←effective_cons_last_target]
    exact effective_spoke_assemble_left u v w x y (Fin.last p)
  have hR : P ⟨p+2,by dsimp [L,EffectiveSpokePathLength]; omega⟩=effectiveWalkTarget v y := by
    rw [←effective_cons_last_target]
    have hEq : (⟨p+2,by dsimp [L,EffectiveSpokePathLength]; omega⟩ : Fin (L+1)) =
        (⟨q,by dsimp [L,EffectiveSpokePathLength]; omega⟩ : Fin (L+1)).rev := by
      apply Fin.ext
      rw [Fin.val_rev]
      dsimp [L,EffectiveSpokePathLength]
      omega
    rw [hEq]
    exact effective_spoke_assemble_right u v w x y (Fin.last q)
  refine ⟨congrArg m h0,congrArg m h1,congrArg m hm,?_,?_⟩
  · change r (P ⟨p,by dsimp [L,EffectiveSpokePathLength]; omega⟩)
      (P ⟨p+1,by dsimp [L,EffectiveSpokePathLength]; omega⟩) = _
    rw [hL,hm]
  · change r (P ⟨p+1,by dsimp [L,EffectiveSpokePathLength]; omega⟩)
      (P ⟨p+2,by dsimp [L,EffectiveSpokePathLength]; omega⟩) = _
    rw [hR,hm,hSym w]

#print axioms effective_spoke_path_step_right
#print axioms effective_spoke_path_terminal_resources
end
end JSP960.TrueFourCycle
