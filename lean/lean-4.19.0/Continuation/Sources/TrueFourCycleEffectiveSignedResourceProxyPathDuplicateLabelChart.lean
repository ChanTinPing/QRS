module

public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicateMiddleWord
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

abbrev EffectiveProxyDuplicateLength (p k q : ℕ) := p+(k+1)+q

def effectiveProxyDuplicateAssemble {I : Type*} {p k q : ℕ}
    (u v : I) (x : Fin p→I) (y : Fin q→I) (w : Fin k→I) :
    Fin (EffectiveProxyDuplicateLength p k q+1)→I := fun i=>
  if hl : i.val≤p then effectiveConsVertex u x ⟨i.val,by omega⟩
  else if hm : i.val<p+(k+1) then w ⟨i.val-(p+1),by omega⟩
  else effectiveConsVertex v y ⟨i.rev.val,by
    rw [Fin.val_rev]
    have hi := i.isLt
    dsimp [EffectiveProxyDuplicateLength] at *
    omega⟩

def effectiveProxyDuplicateLeftSlot (p k q : ℕ) (i : Fin (p+1)) :
    Fin (EffectiveProxyDuplicateLength p k q+1) :=
  ⟨i.val,by have := i.isLt; dsimp [EffectiveProxyDuplicateLength]; omega⟩

def effectiveProxyDuplicateMiddleSlot (p k q : ℕ) (i : Fin k) :
    Fin (EffectiveProxyDuplicateLength p k q+1) :=
  ⟨p+1+i.val,by have := i.isLt; dsimp [EffectiveProxyDuplicateLength]; omega⟩

def effectiveProxyDuplicateRightSlot (p k q : ℕ) (i : Fin (q+1)) :
    Fin (EffectiveProxyDuplicateLength p k q+1) :=
  (⟨i.val,by have := i.isLt; dsimp [EffectiveProxyDuplicateLength]; omega⟩ :
    Fin (EffectiveProxyDuplicateLength p k q+1)).rev

theorem effective_proxy_dup_assemble_left {I : Type*} {p k q : ℕ}
    (u v : I) (x : Fin p→I) (y : Fin q→I) (w : Fin k→I) (i : Fin (p+1)) :
    effectiveProxyDuplicateAssemble u v x y w (effectiveProxyDuplicateLeftSlot p k q i) =
      effectiveConsVertex u x i := by
  unfold effectiveProxyDuplicateAssemble
  rw [dite_eq_left (by have := i.isLt; dsimp [effectiveProxyDuplicateLeftSlot]; omega)]
  rfl

theorem effective_proxy_dup_assemble_mid {I : Type*} {p k q : ℕ}
    (u v : I) (x : Fin p→I) (y : Fin q→I) (w : Fin k→I) (i : Fin k) :
    effectiveProxyDuplicateAssemble u v x y w (effectiveProxyDuplicateMiddleSlot p k q i) = w i := by
  unfold effectiveProxyDuplicateAssemble
  rw [dite_eq_right (by dsimp [effectiveProxyDuplicateMiddleSlot]; omega),
    dite_eq_left (by have := i.isLt; dsimp [effectiveProxyDuplicateMiddleSlot]; omega)]
  apply congrArg w
  apply Fin.ext
  dsimp [effectiveProxyDuplicateMiddleSlot]
  omega

theorem effective_proxy_dup_assemble_right {I : Type*} {p k q : ℕ}
    (u v : I) (x : Fin p→I) (y : Fin q→I) (w : Fin k→I) (i : Fin (q+1)) :
    effectiveProxyDuplicateAssemble u v x y w (effectiveProxyDuplicateRightSlot p k q i) =
      effectiveConsVertex v y i := by
  let j := effectiveProxyDuplicateRightSlot p k q i
  have hJ : p+(k+1)≤j.val := by
    unfold j effectiveProxyDuplicateRightSlot
    rw [Fin.val_rev]
    have := i.isLt
    dsimp [EffectiveProxyDuplicateLength]
    omega
  change effectiveProxyDuplicateAssemble u v x y w j=_
  rw [effectiveProxyDuplicateAssemble,dite_eq_right (by omega),dite_eq_right (by omega)]
  unfold j effectiveProxyDuplicateRightSlot
  simp only [Fin.rev_rev]

@[simp] theorem effective_proxy_duplicate_left_slot_zero (p k q : ℕ) :
    effectiveProxyDuplicateLeftSlot p k q 0=0 := rfl

@[simp] theorem effective_proxy_duplicate_right_slot_zero (p k q : ℕ) :
    effectiveProxyDuplicateRightSlot p k q 0=Fin.last (EffectiveProxyDuplicateLength p k q) := by
  apply Fin.ext
  simp [effectiveProxyDuplicateRightSlot]

#print axioms effective_proxy_dup_assemble_left
#print axioms effective_proxy_dup_assemble_mid
#print axioms effective_proxy_dup_assemble_right
end
end JSP960.TrueFourCycle
