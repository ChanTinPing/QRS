module

public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicateLabelChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Exact unrestricted word census for a duplicated physical stretch
of length k+1. The physical word has k inner labels on that stretch,
regardless of its two independent clock traversals. -/
def effectiveProxyDuplicateWordEquiv {I : Type*} (p k q : ℕ) (u v : I) :
    (Fin p→I) × (Fin q→I) × (Fin k→I) ≃
      {P : Fin (EffectiveProxyDuplicateLength p k q+1)→I //
        P 0=u ∧ P (Fin.last (EffectiveProxyDuplicateLength p k q))=v} where
  toFun z := ⟨effectiveProxyDuplicateAssemble u v z.1 z.2.1 z.2.2,by
    constructor
    · simpa only [effective_proxy_duplicate_left_slot_zero,effectiveConsVertex_zero] using
        effective_proxy_dup_assemble_left u v z.1 z.2.1 z.2.2 0
    · simpa only [effective_proxy_duplicate_right_slot_zero,effectiveConsVertex_zero] using
        effective_proxy_dup_assemble_right u v z.1 z.2.1 z.2.2 0⟩
  invFun P := (
    (fun i=>P.val (effectiveProxyDuplicateLeftSlot p k q i.succ)),
    (fun i=>P.val (effectiveProxyDuplicateRightSlot p k q i.succ)),
    (fun i=>P.val (effectiveProxyDuplicateMiddleSlot p k q i)))
  left_inv z := by
    apply Prod.ext
    · funext i
      exact (effective_proxy_dup_assemble_left u v z.1 z.2.1 z.2.2 i.succ).trans
        (effectiveConsVertex_succ u z.1 i)
    · apply Prod.ext
      · funext i
        exact (effective_proxy_dup_assemble_right u v z.1 z.2.1 z.2.2 i.succ).trans
          (effectiveConsVertex_succ v z.2.1 i)
      · funext i
        exact effective_proxy_dup_assemble_mid u v z.1 z.2.1 z.2.2 i
  right_inv P := by
    apply Subtype.ext
    funext i
    let x := fun j : Fin p=>P.val (effectiveProxyDuplicateLeftSlot p k q j.succ)
    let y := fun j : Fin q=>P.val (effectiveProxyDuplicateRightSlot p k q j.succ)
    let w := fun j : Fin k=>P.val (effectiveProxyDuplicateMiddleSlot p k q j)
    change effectiveProxyDuplicateAssemble u v x y w i=P.val i
    by_cases hL : i.val≤p
    · let j : Fin (p+1) := ⟨i.val,by omega⟩
      have hEq : effectiveProxyDuplicateLeftSlot p k q j=i := Fin.ext rfl
      rw [←hEq,effective_proxy_dup_assemble_left]
      induction j using Fin.cases with
      | zero => rw [effectiveConsVertex_zero,effective_proxy_duplicate_left_slot_zero,P.2.1]
      | succ j => rfl
    · by_cases hM : i.val<p+(k+1)
      · let j : Fin k := ⟨i.val-(p+1),by omega⟩
        have hEq : effectiveProxyDuplicateMiddleSlot p k q j=i := by
          apply Fin.ext
          dsimp [effectiveProxyDuplicateMiddleSlot,j]
          omega
        rw [←hEq,effective_proxy_dup_assemble_mid]
      · have hI := i.isLt
        dsimp [EffectiveProxyDuplicateLength] at hI
        let j : Fin (q+1) := ⟨i.rev.val,by rw [Fin.val_rev]; unfold EffectiveProxyDuplicateLength; omega⟩
        have hEq : effectiveProxyDuplicateRightSlot p k q j=i := by
          have hJ : (effectiveProxyDuplicateRightSlot p k q j).rev=i.rev := by
            unfold effectiveProxyDuplicateRightSlot
            rw [Fin.rev_rev]
          exact Fin.rev_injective hJ
        rw [←hEq,effective_proxy_dup_assemble_right]
        induction j using Fin.cases with
        | zero => rw [effectiveConsVertex_zero,effective_proxy_duplicate_right_slot_zero,P.2.2]
        | succ j => rfl

theorem effective_proxy_duplicate_word_sum {I : Type*} [Fintype I] [DecidableEq I]
    (p k q : ℕ) (u v : I)
    (f : (Fin (EffectiveProxyDuplicateLength p k q+1)→I)→ℝ) :
    (∑ P : {P : Fin (EffectiveProxyDuplicateLength p k q+1)→I //
      P 0=u ∧ P (Fin.last (EffectiveProxyDuplicateLength p k q))=v},f P.val) =
      ∑ x : Fin p→I,∑ y : Fin q→I,∑ w : Fin k→I,f (effectiveProxyDuplicateAssemble u v x y w) := by
  let e := effectiveProxyDuplicateWordEquiv p k q u v
  rw [←e.sum_comp (fun P=>f P.val)]
  simp only [Fintype.sum_prod_type]
  rfl

#print axioms effectiveProxyDuplicateWordEquiv
#print axioms effective_proxy_duplicate_word_sum
end
end JSP960.TrueFourCycle
