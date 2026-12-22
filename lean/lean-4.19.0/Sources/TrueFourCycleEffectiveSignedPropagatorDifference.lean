module

public import TrueFourCycleEffectiveSignedPropagatorBoth
public import TrueFourCycleEffectiveSignedVolterraDifference
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set NormedSpace MeasureTheory Finset intervalIntegral
open scoped Classical BigOperators Interval
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem effective_signed_col_integral_le (H : ℝ→Matrix I I ℝ) (f : ℝ→ℝ)
    (hH : ∀ i j,Continuous (fun t=>H t i j)) (hf : Continuous f)
    {a b : ℝ} (hab : a≤b) (j : I) (h : ∀ t∈Set.Icc a b,columnAbs (H t) j≤f t) :
    (∑ i,|∫ t in a..b,H t i j|)≤∫ t in a..b,f t :=
  effective_signed_row_integral_le (fun t=>(H t)ᵀ) f (fun i j=>hH j i) hf hab j h

theorem effective_signed_op_marginals_mul (A B : EffectiveEucEnd I) {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hA : effectiveTwoMarginals A a) (hB : effectiveTwoMarginals B b) :
    effectiveTwoMarginals (A*B) (a*b) := by
  unfold effectiveTwoMarginals at ⊢
  rw [effective_operator_matrix_mul]
  exact ⟨effective_row_budget_matrix_mul _ _ hb hA.1 hB.1,
    effective_column_budget_matrix_mul _ _ ha hA.2 hB.2⟩

set_option maxHeartbeats 2100000 in
theorem effective_signed_propagator_difference_both (B : EffectiveEucEnd I) (W : ℝ→EffectiveEucEnd I)
    (hW : Continuous W) {C P δ a b : ℝ}
    (hC : 0≤C) (hCap : ∀ t,‖W t‖≤C) (hP : 0≤P) (hδ : 0≤δ) (hab : a≤b)
    (hFix : ∀ t∈Set.Icc 0 (b-a),effectiveTwoMarginals (exp ((-t) • B)) P)
    (hErr : ∀ t∈Set.Icc a b,effectiveTwoMarginals (W t-B) δ)
    (hSmall : (P*δ)*(b-a)≤Real.log 2) :
    ∀ right : Bool,∀ t∈Set.Icc a b,
      effectiveTwoMarginals
        (effectiveOrderedEvolution right a W t-exp ((-(t-a)) • B)) (2*P^2*δ*(t-a)) := by
  intro right t ht
  let F := fun s : ℝ=>exp ((-s) • B)
  let R := fun s=>W s-B
  let E := effectiveOrderedEvolution right a W
  let K := fun s=>if right then E s*R s*F (t-s) else F (t-s)*R s*E s
  let : NormedAlgebra ℚ (EffectiveEucEnd I) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hF : Continuous F :=
    exp_continuous.comp ((continuous_neg : Continuous (fun s : ℝ=> -s)).smul continuous_const)
  have hR : Continuous R := hW.sub continuous_const
  have hE : Continuous E := continuous_iff_continuousAt.mpr fun s=>
    (effective_ordered_evolution_deriv right a W hW hC hCap s).continuousAt
  have hF' : Continuous (fun s=>F (t-s)) := hF.comp (continuous_const.sub continuous_id)
  have hK : Continuous K := by
    cases right
    · change Continuous ((fun s : ℝ => F (t-s)) * R * E)
      exact (hF'.mul hR).mul hE
    · change Continuous (E * R * (fun s : ℝ => F (t-s)))
      exact (hE.mul hR).mul hF'
  have hEntry (i j : I) : Continuous (fun s=>effectiveOperatorMatrix (K s) i j) :=
    (effectiveOpEntryCLM i j).continuous.comp hK
  have hE2 (s : ℝ) (hs : s∈Set.Icc a b) : effectiveTwoMarginals (E s) (2*P) := by
    have H := effective_signed_propagator_both B W hW hC hCap hP hδ hab hFix hErr right s hs
    have hB := effective_signed_volterra_mul_exp_margin hP hδ hs.2 hSmall
    exact ⟨fun i=>(H.1 i).trans hB,fun j=>(H.2 j).trans hB⟩
  have hK2 (s : ℝ) (hs : s∈Set.Icc a t) :
      effectiveTwoMarginals (K s) (2*P^2*δ) := by
    have hFs := hFix (t-s) ⟨sub_nonneg.mpr hs.2,by linarith only [ht.2,hs.1]⟩
    have hs' : s∈Set.Icc a b := ⟨hs.1,hs.2.trans ht.2⟩
    have H : effectiveTwoMarginals (K s) (if right then ((2*P)*δ)*P else (P*δ)*(2*P)) := by
      cases right
      · exact effective_signed_op_marginals_mul (F (t-s)*R s) (E s) (by positivity) (by positivity)
          (effective_signed_op_marginals_mul (F (t-s)) (R s) hP hδ hFs (hErr s hs')) (hE2 s hs')
      · exact effective_signed_op_marginals_mul (E s*R s) (F (t-s)) (by positivity) hP
          (effective_signed_op_marginals_mul (E s) (R s) (by positivity) hδ (hE2 s hs') (hErr s hs')) hFs
    convert H using 1
    cases right <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> ring
  have hDiff (i j : I) :
      |effectiveOperatorMatrix (E t-F (t-a)) i j|=
        |∫ s in a..t,effectiveOperatorMatrix (K s) i j| := by
    have H := effective_fixed_signed_duhamel_entries B W hW hC hCap a t right i j
    have hEq (s : ℝ) :
        (if right then (effectiveOperatorMatrix (E s)*effectiveOperatorMatrix (R s)*
          effectiveOperatorMatrix (F (t-s))) i j else
          (effectiveOperatorMatrix (F (t-s))*effectiveOperatorMatrix (R s)*
            effectiveOperatorMatrix (E s)) i j)=effectiveOperatorMatrix (K s) i j := by
      cases right <;> simp only [K,effective_operator_matrix_mul,ite_true,Bool.false_eq_true,ite_false]
    change effectiveOperatorMatrix (E t) i j=effectiveOperatorMatrix (F (t-a)) i j-
      (∫ s in a..t,if right then (effectiveOperatorMatrix (E s)*effectiveOperatorMatrix (R s)*
        effectiveOperatorMatrix (F (t-s))) i j else
        (effectiveOperatorMatrix (F (t-s))*effectiveOperatorMatrix (R s)*
          effectiveOperatorMatrix (E s)) i j) at H
    simp_rw [hEq] at H
    change |effectiveOpEntryCLM i j (E t-F (t-a))|=_
    rw [map_sub]
    change |effectiveOperatorMatrix (E t) i j-effectiveOperatorMatrix (F (t-a)) i j|=_
    rw [H,sub_right_comm,sub_self,zero_sub,abs_neg]
  have hConst : (∫ s in a..t,(2*P^2*δ:ℝ))=2*P^2*δ*(t-a) := by
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  constructor
  · intro i
    change rowAbs (effectiveOperatorMatrix (E t-F (t-a))) i≤_
    unfold rowAbs
    simp_rw [hDiff]
    exact (effective_signed_row_integral_le _ _ hEntry continuous_const ht.1 i
      (fun s hs=>(hK2 s hs).1 i)).trans_eq hConst
  · intro j
    change columnAbs (effectiveOperatorMatrix (E t-F (t-a))) j≤_
    unfold columnAbs
    simp_rw [hDiff]
    exact (effective_signed_col_integral_le _ _ hEntry continuous_const ht.1 j
      (fun s hs=>(hK2 s hs).2 j)).trans_eq hConst

#print axioms effective_signed_propagator_difference_both
end
end JSP960.TrueFourCycle
