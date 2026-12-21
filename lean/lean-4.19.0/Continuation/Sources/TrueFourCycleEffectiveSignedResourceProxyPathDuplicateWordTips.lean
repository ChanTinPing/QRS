module

public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicateWordEquiv
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix
noncomputable section

theorem effective_proxy_duplicate_assembled_start {I : Type*} {p k q : ℕ}
    (u v : I) (x : Fin p→I) (y : Fin q→I) (w : Fin k→I) :
    effectiveProxyDuplicateMiddleStart (effectiveProxyDuplicateAssemble u v x y w) =
      effectiveWalkTarget u x := by
  change effectiveProxyDuplicateAssemble u v x y w
      (effectiveProxyDuplicateLeftSlot p k q (Fin.last p))=_
  rw [effective_proxy_dup_assemble_left,effective_cons_last_target]

theorem effective_proxy_duplicate_assembled_middle {I : Type*} {p k q : ℕ}
    (u v : I) (x : Fin p→I) (y : Fin q→I) (w : Fin k→I) :
    effectiveProxyDuplicateMiddleWord (effectiveProxyDuplicateAssemble u v x y w) =
      Fin.snoc w (effectiveWalkTarget v y) := by
  funext i
  induction i using Fin.lastCases with
  | cast j =>
    rw [Fin.snoc_castSucc]
    have h : (⟨p+j.castSucc.val+1,by have := j.isLt; dsimp [EffectiveProxyDuplicateLength]; omega⟩ :
      Fin (EffectiveProxyDuplicateLength p k q+1))=effectiveProxyDuplicateMiddleSlot p k q j := by
      apply Fin.ext
      simp [effectiveProxyDuplicateMiddleSlot,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    unfold effectiveProxyDuplicateMiddleWord
    rw [h,effective_proxy_dup_assemble_mid]
  | last =>
    rw [Fin.snoc_last]
    have h : (⟨p+(Fin.last k).val+1,by simp [EffectiveProxyDuplicateLength]; omega⟩ :
      Fin (EffectiveProxyDuplicateLength p k q+1))=
        effectiveProxyDuplicateRightSlot p k q (Fin.last q) := by
      apply Fin.ext
      simp only [Fin.val_last,effectiveProxyDuplicateRightSlot,Fin.val_rev]
      dsimp [EffectiveProxyDuplicateLength]
      omega
    unfold effectiveProxyDuplicateMiddleWord
    rw [h,effective_proxy_dup_assemble_right,effective_cons_last_target]

#print axioms effective_proxy_duplicate_assembled_start
#print axioms effective_proxy_duplicate_assembled_middle
end
end JSP960.TrueFourCycle
