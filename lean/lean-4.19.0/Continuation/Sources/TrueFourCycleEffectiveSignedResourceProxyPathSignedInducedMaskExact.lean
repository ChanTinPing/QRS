module

public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedInjectiveWords
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Exact weighted endpoint identity for any selected common signed
sector that vanishes at a missing consecutive rim. At a missing
closing rim the outside mask is zero. Thus the sole remaining
internal filters are simple and induced, and their two failures
can be charged separately without double counting. -/
theorem effective_proxy_signed_induced_mask_exact
    {g : Graph} {D : ℝ} (u : GraphVertex g) (k : ℕ)
    (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (x y : effectivePhysicalSpoke g u)
    (F : (Fin (k+3)→effectivePhysicalSpoke g u)→ℝ)
    (hZero : ∀ w,(∃ j : Fin (k+2),
      effectivePhysicalLink g u D (w j.castSucc) (w j.succ)=0)→F w=0) :
    let L := k+2
    let I := effectivePhysicalSpoke g u
    let A := effectivePhysicalLink g u D
    let P := {w : Fin (L+1)→I // w 0=x ∧ w (Fin.last L)=y}
    (D*A y x)*(∑ w : {p : Fin (k+3)↪effectivePhysicalSpoke g u //
          p 0=x ∧ p (Fin.last (k+2))=y ∧
          (∀ j : Fin (k+2),effectivePhysicalLink g u D (p j.castSucc) (p j.succ)≠0) ∧
          effectivePhysicalLink g u D (p (Fin.last (k+2))) (p 0)≠0 ∧
          let zs := effectiveProxyStarRecover g u hSort p
          within (conePathVertices u.val zs) g.toFinset⊆conePathCore u.val zs},F w.val) =
    (D*A y x)*(∑ w : P,if effectiveProxyWordInduced u hSort w.val then F w.val else 0) := by
  classical
  intro L I A P
  by_cases hClose : A y x=0
  · simp only [hClose,mul_zero,zero_mul]
  · rw [effective_proxy_occupied_embedding_word_sum (L:=k+2) (D:=D) u hSort x y F]
    congr 1
    rw [sum_filter]
    apply sum_congr rfl
    intro w _
    by_cases hI : effectiveProxyWordInduced u hSort w.val
    · by_cases hR : ∀ j : Fin L,A (w.val j.castSucc) (w.val j.succ)≠0
      · rw [ite_eq_left ⟨hR,hClose,hI⟩,ite_eq_left hI]
      · have hMiss : ∃ j : Fin L,A (w.val j.castSucc) (w.val j.succ)=0 := by
          push Not at hR
          exact hR
        have hF := hZero w.val hMiss
        simp only [hF,ite_self]
    · simp only [hI,and_false,ite_false]

#print axioms effective_proxy_signed_induced_mask_exact
end
end JSP960.TrueFourCycle
