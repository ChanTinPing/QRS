module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryExactPhase
public import TrueFourCycleEffectiveSharedFactorFixedEnds
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

def effectiveProxyRightEmptyAssemble {I : Type*} {p : ℕ}
    (u v : I) (x : Fin p→I) : Fin (p+2)→I :=
  Fin.snoc (α:=fun _ : Fin (p+2)=>I) (effectiveConsVertex u x) v

/-- A fixed-endpoint boundary word has one arm and its last rim.
Its middle labels are exactly the left ordinary-word labels. -/
def effectiveProxyRightEmptyWordsEquiv {I : Type*} (p : ℕ) (u v : I) :
    (Fin p→I) ≃ {P : Fin (p+2)→I // P 0=u ∧ P (Fin.last (p+1))=v} where
  toFun x := ⟨effectiveProxyRightEmptyAssemble u v x,by
    constructor
    · change Fin.snoc (α:=fun _ : Fin (p+2)=>I) (effectiveConsVertex u x) v (0:Fin (p+1)).castSucc=u
      rw [Fin.snoc_castSucc,effectiveConsVertex_zero]
    · exact Fin.snoc_last _ _⟩
  invFun P := fun j=>P.val j.succ.castSucc
  left_inv x := by
    funext j
    unfold effectiveProxyRightEmptyAssemble
    dsimp only
    rw [Fin.snoc_castSucc,effectiveConsVertex_succ]
  right_inv P := by
    apply Subtype.ext
    funext j
    let x := fun i : Fin p=>P.val i.succ.castSucc
    change Fin.snoc (α:=fun _ : Fin (p+2)=>I) (effectiveConsVertex u x) v j=P.val j
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last,P.2.2]
    | cast j =>
      rw [Fin.snoc_castSucc]
      induction j using Fin.cases with
      | zero =>
        have he : (0:Fin (p+1)).castSucc=(0:Fin (p+2)) := rfl
        rw [he,effectiveConsVertex_zero,P.2.1]
      | succ j => rfl

theorem effective_proxy_right_empty_last_rim {I : Type*} {p : ℕ}
    (u v : I) (x : Fin p→I) :
    effectiveProxyRightEmptyAssemble u v x (Fin.last p).castSucc=effectiveWalkTarget u x ∧
    effectiveProxyRightEmptyAssemble u v x (Fin.last p).succ=v := by
  unfold effectiveProxyRightEmptyAssemble
  constructor
  · rw [Fin.snoc_castSucc,effective_cons_last_target]
  · change Fin.snoc (α:=fun _ : Fin (p+2)=>I) (effectiveConsVertex u x) v (Fin.last (p+1))=v
    exact Fin.snoc_last _ _

#print axioms effectiveProxyRightEmptyWordsEquiv
end
end JSP960.TrueFourCycle
