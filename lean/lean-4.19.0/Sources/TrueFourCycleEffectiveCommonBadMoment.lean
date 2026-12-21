module

public import TrueFourCycleEffectiveConnectedMismatch
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

/-- A common private-depth guard can be paid once in the probability
notation, multiplied by exactly twice the number of readouts. -/
theorem effective_connected_moment_common_bad_bound {I X : Type*}
    [Fintype I] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (F G : I→X→ℝ) (bad : Set X)
    (hF : ∀ i,Measurable (F i)) (hG : ∀ i,Measurable (G i))
    (bF : ∀ i x,F i x∈Set.Icc (0:ℝ) 1) (bG : ∀ i x,G i x∈Set.Icc (0:ℝ) 1)
    (hEq : ∀ᵐ x ∂P, x∉bad→∀ i,F i x=G i x) :
    |effectiveConnectedReadMoment P F-effectiveConnectedReadMoment P G| ≤
      (2*(Fintype.card I:ℝ))*(P bad).toReal := by
  refine (effective_bounded_connected_moment_mismatch P F G hF hG bF bG).trans ?_
  have hi (i : I) : (P {x | F i x≠G i x}).toReal≤(P bad).toReal := by
    apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono_ae
    filter_upwards [hEq] with x hx
    intro h
    by_contra hb
    exact h (hx hb i)
  calc
    _ ≤ 2*∑ _i : I,(P bad).toReal :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _=>hi i)) (by norm_num)
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

theorem effective_triple_connected_common_bad_bound {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (F G : Fin 3→X→ℝ) (bad : Set X)
    (hF : ∀ i,Measurable (F i)) (hG : ∀ i,Measurable (G i))
    (bF : ∀ i x,F i x∈Set.Icc (0:ℝ) 1) (bG : ∀ i x,G i x∈Set.Icc (0:ℝ) 1)
    (hEq : ∀ᵐ x ∂P, x∉bad→∀ i,F i x=G i x) :
    |((∫ x,F 0 x*F 1 x*F 2 x∂P)-(∫ x,F 0 x∂P)*(∫ x,F 1 x∂P)*(∫ x,F 2 x∂P)) -
      ((∫ x,G 0 x*G 1 x*G 2 x∂P)-(∫ x,G 0 x∂P)*(∫ x,G 1 x∂P)*(∫ x,G 2 x∂P))| ≤
      6*(P bad).toReal := by
  have H := effective_connected_moment_common_bad_bound P F G bad hF hG bF bG hEq
  have hCoef : (2*(Fintype.card (Fin 3):ℝ))*(P bad).toReal=6*(P bad).toReal := by norm_num
  rw [hCoef] at H
  simpa [effectiveConnectedReadMoment,Fin.prod_univ_succ,mul_assoc] using H

#print axioms effective_triple_connected_common_bad_bound
end
end JSP960.TrueFourCycle
