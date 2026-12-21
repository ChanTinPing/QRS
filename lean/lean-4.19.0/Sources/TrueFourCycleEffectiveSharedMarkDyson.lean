module

public import TrueFourCycleEffectiveSharedMarkAnchor
public import TrueFourCycleEffectiveDysonJointClock
public import TrueFourCycleEffectiveDuhamelOrdinaryStep
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set intervalIntegral
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_ordered_marginal_matrix_continuous
    (right : Bool) (F : ℝ→EffectiveEucEnd I) (hF : Continuous F)
    {C : ℝ} (hC : 0≤C) (hB : ∀ t,‖F t‖≤C) (b : ℝ) :
    Continuous (fun a=>effectiveOperatorMatrix (effectiveOrderedEvolution right a F b)) := by
  have hh := effective_ordered_evolution_joint_continuous right F hF hC hB
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (effectiveOpEntryCLM i j).continuous.comp
    (hh.comp (continuous_id.prodMk continuous_const))

/-- A physical mark shared once by two endpoints has both signed
propagators on its actual time interval. The signed terminal estimate
here requires no separately assumed integrability of a moving arm. -/
theorem effective_shared_mark_uses_dyson
    (l r : Bool) (F G : ℝ→EffectiveEucEnd I) (C : ℝ→Matrix I I ℝ)
    (hF : Continuous F) (hG : Continuous G) (hC : Continuous C)
    {a b bL bR U V p q M : ℝ} (hab : a≤b) (hU : 0≤U) (hV : 0≤V)
    (hFB : ∀ s,‖F s‖≤U) (hGB : ∀ s,‖G s‖≤V)
    (hp : 0≤p) (hq : 0≤q) (hM : 0≤M)
    (hL : ∀ s∈Ioc a b,effectiveTwoMarginals (effectiveOrderedEvolution l s F bL) p)
    (hR : ∀ s∈Ioc a b,effectiveTwoMarginals (effectiveOrderedEvolution r s G bR) q)
    (hCore : ∀ s∈Ioc a b,effectiveEntryAbsSum (C s)≤M*Real.exp s) :
    let A := fun s=>effectiveOperatorMatrix (effectiveOrderedEvolution l s F bL)
    let B := fun s=>(effectiveOperatorMatrix (effectiveOrderedEvolution r s G bR))ᵀ
    effectiveEntryAbsSum (effectiveEntryIntegral (volume.restrict (Ioc a b))
      (fun s=>A s*C s*B s)) ≤ (p*q)*M*Real.exp b := by
  let A := fun s=>effectiveOperatorMatrix (effectiveOrderedEvolution l s F bL)
  let B := fun s=>(effectiveOperatorMatrix (effectiveOrderedEvolution r s G bR))ᵀ
  have hA : Continuous A := effective_ordered_marginal_matrix_continuous l F hF hU hFB bL
  have hB' : Continuous B := by
    have h := effective_ordered_marginal_matrix_continuous r G hG hV hGB bR
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply i).comp ((continuous_apply j).comp h)
  have hP : Continuous (fun t=>A t*C t*B t) := (hA.mul hC).mul hB'
  have hInt (i j : I) : Integrable (fun s=>(A s*C s*B s) i j) (volume.restrict (Ioc a b)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (((continuous_apply j).comp ((continuous_apply i).comp hP)).intervalIntegrable a b)
  refine effective_signed_shared_mark_anchor A C B hab hp hq hM hInt (fun s hs=> ?_)
  exact ⟨(hL s hs).2,(hR s hs).2,hCore s hs⟩

#print axioms effective_shared_mark_uses_dyson
end
end JSP960.TrueFourCycle
