module

public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicateWordTips
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix
noncomputable section

theorem effective_proxy_duplicate_exterior_phase_steps {I : Type*}
    {p k q : ℕ} (u v : I) (x : Fin p→I) (y : Fin q→I) (w : Fin k→I)
    (m : I→Measure ℝ) (r : I→I→Measure ℝ) (hSym : ∀ i j,r i j=r j i) (D : ℝ) :
    let L := EffectiveProxyDuplicateLength p k q
    let P := effectiveProxyDuplicateAssemble u v x y w
    let hL : p+(k+1)≤L := by unfold L EffectiveProxyDuplicateLength; omega
    let hR : q+(k+1)≤L := by unfold L EffectiveProxyDuplicateLength; omega
    let ν := effectiveLabelPathLifetimes P m r
    let W := fun z a b=>effectiveLinkPhaseRate D z *
      effectiveLifetimeTransition m r (effectiveLinkPhysicalTime D z) a b
    (∀ i : Fin p,∀ z, effectiveLinkPhaseRate D z *
      effectiveSpokeLeftStep hL ν (Fin.castAdd (k+1) i) (effectiveLinkPhysicalTime D z) =
        effectiveWalkStep W u x i z) ∧
    ∀ i : Fin q,∀ z, effectiveLinkPhaseRate D z *
      effectiveSpokeRightStep hR ν (Fin.castAdd (k+1) i) (effectiveLinkPhysicalTime D z) =
        effectiveWalkStep W v y i z := by
  intro L P hL hR ν W
  constructor
  · intro i z
    let j := (Fin.castAdd (k+1) i).castLE hL
    have h₀ : j.castSucc=effectiveProxyDuplicateLeftSlot p k q i.castSucc := Fin.ext rfl
    have h₁ : j.succ=effectiveProxyDuplicateLeftSlot p k q i.succ := Fin.ext rfl
    change effectiveLinkPhaseRate D z * effectiveLifetimeTransition m r
        (effectiveLinkPhysicalTime D z) (P j.castSucc) (P j.succ) =
      effectiveWalkStep W u x i z
    unfold P effectiveWalkStep
    rw [h₀,h₁,effective_proxy_dup_assemble_left,effective_proxy_dup_assemble_left]
    rfl
  · intro i z
    let j := ((Fin.castAdd (k+1) i).castLE hR).rev
    rw [effective_proxy_label_right_step_reverse hR P m r hSym]
    have h₀ : j.succ=effectiveProxyDuplicateRightSlot p k q i.castSucc := by
      apply Fin.ext
      simp only [j,L,EffectiveProxyDuplicateLength,effectiveProxyDuplicateRightSlot,
        Fin.val_rev,Fin.val_succ,Fin.coe_castSucc,Fin.coe_castLE,Fin.coe_castAdd]
      have := i.isLt
      omega
    have h₁ : j.castSucc=effectiveProxyDuplicateRightSlot p k q i.succ := by
      apply Fin.ext
      simp only [j,L,EffectiveProxyDuplicateLength,effectiveProxyDuplicateRightSlot,
        Fin.val_rev,Fin.val_succ,Fin.coe_castSucc,Fin.coe_castLE,Fin.coe_castAdd]
      omega
    change effectiveLinkPhaseRate D z * effectiveLifetimeTransition m r
        (effectiveLinkPhysicalTime D z) (P j.succ) (P j.castSucc) =
      effectiveWalkStep W v y i z
    unfold P effectiveWalkStep
    rw [h₀,h₁,effective_proxy_dup_assemble_right,effective_proxy_dup_assemble_right]
    rfl

#print axioms effective_proxy_duplicate_exterior_phase_steps
end
end JSP960.TrueFourCycle
