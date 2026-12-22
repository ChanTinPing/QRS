module

public import TrueFourCycleEffectiveDissipation
public import TrueFourCycleEffectiveFlatProjector
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped RealInnerProductSpace
noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
abbrev EffectiveEnd (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := F →L[ℝ] F

theorem effective_left_operator_evolution_bound
    (E : ℝ→EffectiveEnd F) (P : EffectiveEnd F) (R : ℝ→EffectiveEnd F)
    {a b δ : ℝ} (hab : a≤b) (hInit : E a=1)
    (hP : ∀ y : F, (0:ℝ) ≤ inner ℝ y (P y))
    (hR : ∀ t∈Set.Icc a b, ‖R t‖≤δ)
    (hDiff : ∀ t∈Set.Icc a b, HasDerivAt E (-((P+R t)*E t)) t) :
    ‖E b‖≤Real.exp (δ*(b-a)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _)
  intro x
  have hd (t : ℝ) (ht : t∈Set.Icc a b) :
      HasDerivAt (fun s=>E s x) (-(P (E t x)+R t (E t x))) t := by
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
      (hDiff t ht).clm_apply (hasDerivAt_const t x)
  have hv := nonautonomous_dissipative_link_norm (fun s=>E s x) P R hab hP hR hd
  simpa [hInit] using hv

section Complete
variable [CompleteSpace F]

def effectiveRealAdjoint : EffectiveEnd F →L[ℝ] EffectiveEnd F :=
  (show EffectiveEnd F →ₗ[ℝ] EffectiveEnd F from
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun _ _=>map_add _ _ _
      map_smul' := by intro a T; simp }).mkContinuous 1
      (fun x => by
        change ‖ContinuousLinearMap.adjoint x‖ ≤ 1 * ‖x‖
        rw [one_mul, ContinuousLinearMap.adjoint.norm_map])

theorem effective_right_operator_evolution_bound
    (E : ℝ→EffectiveEnd F) (P : EffectiveEnd F) (R : ℝ→EffectiveEnd F)
    {a b δ : ℝ} (hab : a≤b) (hInit : E a=1)
    (hP : ∀ y : F, (0:ℝ) ≤ inner ℝ y (P y))
    (hR : ∀ t∈Set.Icc a b, ‖R t‖≤δ)
    (hDiff : ∀ t∈Set.Icc a b, HasDerivAt E (-(E t*(P+R t))) t) :
    ‖E b‖≤Real.exp (δ*(b-a)) := by
  let adj : EffectiveEnd F →L[ℝ] EffectiveEnd F := effectiveRealAdjoint
  have hA (T : EffectiveEnd F) : adj T=star T := rfl
  have hN (T : EffectiveEnd F) : ‖adj T‖=‖T‖ := ContinuousLinearMap.adjoint.norm_map T
  rw [←hN (E b)]
  apply effective_left_operator_evolution_bound (fun t=>adj (E t)) (adj P)
    (fun t=>adj (R t)) hab
  · rw [hInit,hA,star_one]
  · intro y
    rw [hA,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
    exact hP y
  · intro t ht
    rw [hN]
    exact hR t ht
  · intro t ht
    have h := adj.hasFDerivAt.comp_hasDerivAt t (hDiff t ht)
    simpa only [Function.comp_def,hA,star_neg,star_mul,star_add] using h

#print axioms effective_left_operator_evolution_bound
#print axioms effective_right_operator_evolution_bound
end Complete
end
end JSP960.TrueFourCycle
