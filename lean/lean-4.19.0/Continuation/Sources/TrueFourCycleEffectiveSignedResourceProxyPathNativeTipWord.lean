module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeClosedChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open scoped BigOperators
noncomputable section

/-- Cast the physical ordered path into exactly the word and two-tail
slots of the accepted two-step estimate. No label is sampled twice. -/
def effectiveProxyTwoTipWord {I : Type*} (k : ℕ) (w : Fin (k+3)→I) :
    (Fin k→I)×I :=
  (fun i=>w ⟨i.val+1,by omega⟩,w ⟨k+1,by omega⟩)

theorem effective_proxy_two_tip_word_injective_on_boundary {I : Type*} (k : ℕ)
    (w z : Fin (k+3)→I) (h0 : w 0=z 0)
    (hLast : w (Fin.last (k+2))=z (Fin.last (k+2)))
    (hEq : effectiveProxyTwoTipWord k w=effectiveProxyTwoTipWord k z) : w=z := by
  funext j
  by_cases hj : j.val=0
  · have hj' : j=0 := Fin.ext hj
    rw [hj',h0]
  · by_cases hLast' : j.val=k+2
    · have hj' : j=Fin.last (k+2) := Fin.ext hLast'
      rw [hj',hLast]
    · by_cases ht : j.val=k+1
      · have hj' : j=(⟨k+1,by omega⟩ : Fin (k+3)) := Fin.ext ht
        rw [hj']
        exact congrArg Prod.snd hEq
      · let i : Fin k := ⟨j.val-1,by have := j.isLt;omega⟩
        have he : (⟨i.val+1,by omega⟩ : Fin (k+3))=j := by
          apply Fin.ext
          dsimp [i]
          omega
        have H := congrFun (congrArg Prod.fst hEq) i
        simpa only [effectiveProxyTwoTipWord,he] using H

theorem effective_proxy_two_tip_edges {I : Type*} (k : ℕ) (w : Fin (k+3)→I)
    (A : Matrix I I ℝ) (D : ℝ) (h : ∀ i : Fin (k+2),A (w i.castSucc) (w i.succ)=D⁻¹) :
    let x := effectiveProxyTwoTipWord k w
    let u := w 0
    let v := w (Fin.last (k+2))
    (∏ j : Fin k,effectiveWalkStep (fun _=>A) u x.1 j 0)*
      A (effectiveWalkTarget u x.1) x.2*A x.2 v=(D⁻¹)^(k+2) := by
  intro x u v
  have hv (j : Fin k) :
      ((Fin.cons (α:=fun _ : Fin (k+1)=>I) u x.1) j.castSucc)=w ⟨j.val,by omega⟩ := by
    by_cases H : j.val=0
    · have H' : j.castSucc=(0:Fin (k+1)) := Fin.ext H
      rw [H',Fin.cons_zero]
      exact congrArg w (show (0 : Fin (k+3)) = ⟨j.val, by omega⟩ from Fin.ext H.symm)
    · let i : Fin k := ⟨j.val-1,by have := j.isLt;omega⟩
      have H' : i.succ=j.castSucc := by apply Fin.ext; dsimp [i]; omega
      rw [←H',Fin.cons_succ]
      change w ⟨i.val+1,by omega⟩=_
      congr 1
      apply Fin.ext
      dsimp [i]
      omega
  have hStep (j : Fin k) : effectiveWalkStep (fun _=>A) u x.1 j 0=D⁻¹ := by
    rw [effectiveWalkStep,hv j]
    exact h ⟨j.val,by omega⟩
  have hTarget : effectiveWalkTarget u x.1=w ⟨k,by omega⟩ := by
    cases k <;> rfl
  have hNext : A (effectiveWalkTarget u x.1) x.2=D⁻¹ := by
    rw [hTarget]
    exact h ⟨k,by omega⟩
  have hEnd : A x.2 v=D⁻¹ := h (Fin.last (k+1))
  simp only [hStep,hNext,hEnd,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

#print axioms effective_proxy_two_tip_word_injective_on_boundary
#print axioms effective_proxy_two_tip_edges
end
end JSP960.TrueFourCycle
