module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryWordEquiv
public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryLeftExactPhase
public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicatePhysicalMiddle
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

def effectiveProxyBoundaryReverse {I : Type*} (p : ℕ) (u v : I) :
    {P : Fin (p+2)→I // P 0=u ∧ P (Fin.last (p+1))=v} ≃
    {P : Fin (p+2)→I // P 0=v ∧ P (Fin.last (p+1))=u} where
  toFun P := ⟨fun i=>P.val i.rev,by simpa using And.intro P.2.2 P.2.1⟩
  invFun P := ⟨fun i=>P.val i.rev,by simpa using And.intro P.2.2 P.2.1⟩
  left_inv P := by apply Subtype.ext; funext i; exact congrArg P.val (Fin.rev_rev i)
  right_inv P := by apply Subtype.ext; funext i; exact congrArg P.val (Fin.rev_rev i)

def effectiveProxyLeftEmptyWordsEquiv {I : Type*} (p : ℕ) (u v : I) :
    (Fin p→I) ≃ {P : Fin (p+2)→I // P 0=u ∧ P (Fin.last (p+1))=v} :=
  (effectiveProxyRightEmptyWordsEquiv p v u).trans (effectiveProxyBoundaryReverse p v u)

theorem effective_proxy_boundary_reversed_last_rim {I : Type*} {p : ℕ}
    (u v : I) (x : Fin p→I) :
    let P := (effectiveProxyLeftEmptyWordsEquiv p u v x).val
    P (0:Fin (p+1)).succ=effectiveWalkTarget v x ∧ P (0:Fin (p+1)).castSucc=u := by
  intro P
  have h : ((0:Fin (p+1)).succ).rev=(Fin.last p).castSucc := by
    apply Fin.ext
    simp only [Fin.val_rev,Fin.val_succ,Fin.val_zero,Fin.val_castSucc,Fin.val_last]
    omega
  have h1 : ((0:Fin (p+1)).castSucc).rev=(Fin.last p).succ := by
    apply Fin.ext
    simp only [Fin.val_rev,Fin.val_succ,Fin.val_zero,Fin.val_castSucc,Fin.val_last]
    omega
  change effectiveProxyRightEmptyAssemble v u x ((0:Fin (p+1)).succ).rev=effectiveWalkTarget v x ∧
    effectiveProxyRightEmptyAssemble v u x ((0:Fin (p+1)).castSucc).rev=u
  rw [h,h1]
  exact effective_proxy_right_empty_last_rim v u x

#print axioms effectiveProxyLeftEmptyWordsEquiv
end
end JSP960.TrueFourCycle
