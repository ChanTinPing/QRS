module

public import TrueFourCycleEffectiveSignedPrefixTwoArmOrdered
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators Interval
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_left_unit_dyson_marginals
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) (k : ℕ)
    {a b C : ℝ} (hab : a≤b) (hC : 0≤C)
    (h : ∀ t,effectiveTwoMarginals (F t) C) :
    effectiveTwoMarginals (orderedLinkDyson false a F (fun _=>1) k b)
      ((C*(b-a))^k/(k.factorial:ℝ)) := by
  let W := fun t=>effectiveOperatorMatrix (F t)
  let A := effectivePhaseWordProduct W k
  let μ := (Measure.pi fun _ : Fin k=>volume.restrict (Icc (0:ℝ) (b-a))).restrict
    {x | EffectiveOrderedMarkWindow x k 0 (b-a)}
  have hM : ∀ x,effectiveTwoMarginals (F x) C := h
  -- Apply the ordered payload with a translated clock box, to keep the
  -- exact simplex mass even when the physical time start is not zero.
  let F₀ := fun t=>F (a+t)
  have hF₀ : Continuous F₀ := hF.comp (continuous_const.add continuous_id)
  let W₀ := fun t=>effectiveOperatorMatrix (F₀ t)
  have hW₀ : Continuous W₀ := effective_operator_matrix_continuous.comp hF₀
  let A₀ := effectivePhaseWordProduct W₀ k
  have hOrd := effective_phase_ordered_word_factorial W₀ hW₀ hC (sub_nonneg.mpr hab)
    (fun t=> (hM (a+t)).1) (fun t=> (hM (a+t)).2) k
  -- The following recursion uses the phase origin a, rather than assume
  -- a itself is positive. Both iterations are the same translated curve.
  have hShift : ∀ l t,orderedLinkDyson false a F (fun _=>1) l (a+t) =
      orderedLinkDyson false 0 F₀ (fun _=>1) l t := by
    intro l
    induction l with
    | zero => intro t; rfl
    | succ l ih =>
      intro t
      change (∫ y in a..a+t,-(F y*orderedLinkDyson false a F (fun _=>1) l y)) =
        ∫ y in (0:ℝ)..t,-(F₀ y*orderedLinkDyson false 0 F₀ (fun _=>1) l y)
      have he (y : ℝ) : F₀ y * orderedLinkDyson false 0 F₀ (fun _=>1) l y =
          F (a+y)*orderedLinkDyson false a F (fun _=>1) l (a+y) := by
        rw [ih]
      simp_rw [he,add_comm a]
      simpa using (intervalIntegral.integral_comp_add_right (fun y=>-(F y*orderedLinkDyson false a F
        (fun _=>1) l y)) a (a:=0) (b:=t)).symm
  have hChart (i j : I) : effectiveOperatorMatrix
      (orderedLinkDyson false 0 F₀ (fun _=>1) k (b-a)) i j =
      (-1:ℝ)^k * effectiveEntryIntegral (effectiveOrderedPhaseMeasure k (b-a)) A₀ i j := by
    have hOne (t : ℝ) : effectiveOperatorMatrix (1 : EffectiveEucEnd I)=1 := by
      rw [←map_one (effectiveMatrixCLM (I:=I)),effective_operator_matrix_clm]
    have hWord : ∀ l (z : Fin l→ℝ) (t : ℝ),
      effectivePhaseWordLeaf W₀ (fun _=>effectiveOperatorMatrix (1:EffectiveEucEnd I)) l z t =
        effectivePhaseWordProduct W₀ l z := by
      intro l
      induction l with
      | zero => intro z t; exact hOne t
      | succ l ih => intro z t; rw [effectivePhaseWordLeaf,effectivePhaseWordProduct,ih]
    rw [effective_dyson_left_prefix_payload F₀ (fun _=>1) hF₀ continuous_const k
      (S:=b-a) (a:=0) (b:=b-a) le_rfl (sub_nonneg.mpr hab) le_rfl]
    change (-1:ℝ)^k * effectiveOrderedPayload _ 0 (b-a) (fun z=>
      effectivePhaseWordLeaf W₀ (fun _=>effectiveOperatorMatrix (1:EffectiveEucEnd I)) k z (b-a) i j) = _
    simp_rw [hWord]
    rw [effective_ordered_payload_as_restricted]
    rfl
  rw [show b=a+(b-a) by ring, hShift]
  rw [show a+(b-a)-a=b-a by ring]
  unfold effectiveTwoMarginals
  constructor
  · intro i
    simp only [rowAbs,hChart,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact hOrd.1 i
  · intro j
    simp only [columnAbs,hChart,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact hOrd.2 j

#print axioms effective_left_unit_dyson_marginals
end
end JSP960.TrueFourCycle

