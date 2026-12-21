module

public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicatePhysicalMiddle
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Finset Set
open scoped BigOperators Classical
noncomputable section

def effectiveProxyDuplicateMiddleStart {I : Type*} {p k q : ℕ}
    (P : Fin ((p+k+q)+1)→I) : I :=
  P ⟨p,by omega⟩

def effectiveProxyDuplicateMiddleWord {I : Type*} {p k q : ℕ}
    (P : Fin ((p+k+q)+1)→I) : Fin k→I := fun i=>
  P ⟨p+i.val+1,by have := i.isLt; omega⟩

theorem effective_proxy_middle_previous_label {I : Type*} {p k q : ℕ}
    (P : Fin ((p+k+q)+1)→I) (i : Fin k) :
    (Fin.cons (α:=fun _ : Fin (k+1)=>I) (effectiveProxyDuplicateMiddleStart P)
      (effectiveProxyDuplicateMiddleWord P)) i.castSucc =
        P ⟨p+i.val,by have := i.isLt; omega⟩ := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · change P _=P _
      apply congrArg P
      apply Fin.ext
      simp only [Fin.val_succ]
      omega

/-- The stamped physical middle block is exactly the (D_{ab})
word atom. The second arm's chronological slots are reversed
once in this formula, before taking the product over physical moves. -/
theorem effective_proxy_duplicate_middle_word_exact {I : Type*} [Fintype I] [DecidableEq I]
    {p k q : ℕ} (P : Fin ((p+k+q)+1)→I) (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    (hSym : ∀ i j,r i j=r j i)
    (D : ℝ) (a b : Fin k→ℝ) :
    let L := p+k+q
    let hL : p+k≤L := by omega
    let hR : q+k≤L := by omega
    let ν := effectiveLabelPathLifetimes P m r
    let W := fun z x y=>effectiveLinkPhaseRate D z *
      effectiveLifetimeTransition m r (effectiveLinkPhysicalTime D z) x y
    (∏ i : Fin k,
      (effectiveLinkPhaseRate D (a i)*
        effectiveSpokeLeftStep hL ν (Fin.natAdd p i) (effectiveLinkPhysicalTime D (a i))) *
      (effectiveLinkPhaseRate D (b i.rev)*
        effectiveSpokeRightStep hR ν (Fin.natAdd q i.rev) (effectiveLinkPhysicalTime D (b i.rev)))) =
      ∏ i : Fin k,effectiveDuplicateWeightOnWalk W W a (fun j=>b j.rev)
        (effectiveProxyDuplicateMiddleStart P) (effectiveProxyDuplicateMiddleWord P) i := by
  intro L hL hR ν W
  apply Finset.prod_congr rfl
  intro i _
  rw [effective_proxy_duplicate_middle_phase_steps P m r hSym D a b i]
  unfold effectiveDuplicateWeightOnWalk effectiveWalkStep
  rw [effective_proxy_middle_previous_label]
  rfl

#print axioms effective_proxy_duplicate_middle_word_exact
end
end JSP960.TrueFourCycle
