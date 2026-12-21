module

public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicateExactArms
public import TrueFourCycleEffectiveDuplicateWalkExpansion
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Finset Set
open scoped BigOperators Classical
noncomputable section

variable {I : Type*}

/-- The normalized left and right words use the actual arrival-side
survival. On the reflected right side this is the earlier vertex of
the unreflected path, not the same arrival tail as the left move. -/
theorem effective_proxy_label_right_step_reverse {L k : ℕ} (hk : k≤L)
    (P : Fin (L+1)→I) (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    (hSym : ∀ i j,r i j=r j i) (i : Fin k) (t : ℝ) :
    let j := (i.castLE hk).rev
    effectiveSpokeRightStep hk (effectiveLabelPathLifetimes P m r) i t =
      effectiveLifetimeTransition m r t (P j.succ) (P j.castSucc) := by
  intro j
  have hAt : (i.castLE hk).succ.rev=j.castSucc := by
    apply Fin.ext
    simp only [j,Fin.val_rev,Fin.val_succ,Fin.coe_castSucc]
    omega
  unfold effectiveSpokeRightStep
  dsimp only
  rw [hAt]
  change offLifetimeTail (m (P j.castSucc)) t*offLifetimeTail (r (P j.castSucc) (P j.succ)) t =
    offLifetimeTail (m (P j.castSucc)) t*offLifetimeTail (r (P j.succ) (P j.castSucc)) t
  rw [hSym (P j.castSucc) (P j.succ)]

/-- For position i of the duplicated segment the two tapes read the
same physical rim, in opposite directions; their clocks a i and
b i.rev are not identified. Each transition has its own Jacobian. -/
theorem effective_proxy_duplicate_middle_phase_steps {p k q : ℕ}
    (P : Fin ((p+k+q)+1)→I) (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    (hSym : ∀ i j,r i j=r j i)
    (D : ℝ) (a b : Fin k→ℝ) (i : Fin k) :
    let L := p+k+q
    let hL : p+k≤L := by omega
    let hR : q+k≤L := by omega
    let ν := effectiveLabelPathLifetimes P m r
    let j : Fin L := ⟨p+i.val,by have := i.isLt; omega⟩
    let W := fun z x y=>effectiveLinkPhaseRate D z *
      effectiveLifetimeTransition m r (effectiveLinkPhysicalTime D z) x y
    (effectiveLinkPhaseRate D (a i)*
      effectiveSpokeLeftStep hL ν (Fin.natAdd p i) (effectiveLinkPhysicalTime D (a i))) *
    (effectiveLinkPhaseRate D (b i.rev)*
      effectiveSpokeRightStep hR ν (Fin.natAdd q i.rev) (effectiveLinkPhysicalTime D (b i.rev))) =
      W (a i) (P j.castSucc) (P j.succ)*W (b i.rev) (P j.succ) (P j.castSucc) := by
  intro L hL hR ν j W
  have h₂ : ((Fin.natAdd q i.rev).castLE hR).rev=j := by
    exact effective_overlap_reflected_position (p:=p) (q:=q) i
  have h₁ : (Fin.natAdd p i).castLE hL=j := Fin.ext rfl
  rw [effective_proxy_label_right_step_reverse hR P m r hSym]
  rw [h₂]
  change (effectiveLinkPhaseRate D (a i)*
    effectiveLifetimeTransition m r (effectiveLinkPhysicalTime D (a i))
      (P ((Fin.natAdd p i).castLE hL).castSucc)
      (P ((Fin.natAdd p i).castLE hL).succ))*_ = _
  rw [h₁]

#print axioms effective_proxy_duplicate_middle_phase_steps
end
end JSP960.TrueFourCycle
