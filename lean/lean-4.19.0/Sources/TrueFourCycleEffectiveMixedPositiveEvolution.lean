module

public import TrueFourCycleEffectiveSignedPrefixHeadBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set MeasureTheory Finset Filter
open scoped BigOperators Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_tm_closed (P : ℝ) :
    IsClosed {F : EffectiveEucEnd I | effectiveTwoMarginals F P} := by
  have hR (i : I) : IsClosed {F : EffectiveEucEnd I | rowAbs (effectiveOperatorMatrix F) i≤P} := by
    apply isClosed_le _ continuous_const
    unfold rowAbs
    exact continuous_finset_sum _ (fun j _=>((effectiveOpEntryCLM i j).continuous).abs)
  have hC (j : I) : IsClosed {F : EffectiveEucEnd I | columnAbs (effectiveOperatorMatrix F) j≤P} := by
    apply isClosed_le _ continuous_const
    unfold columnAbs
    exact continuous_finset_sum _ (fun i _=>((effectiveOpEntryCLM i j).continuous).abs)
  rw [show {F : EffectiveEucEnd I | effectiveTwoMarginals F P} =
    (⋂ i,{F : EffectiveEucEnd I | rowAbs (effectiveOperatorMatrix F) i≤P}) ∩
    (⋂ j,{F : EffectiveEucEnd I | columnAbs (effectiveOperatorMatrix F) j≤P}) by
      ext F; simp [effectiveTwoMarginals]]
  exact (isClosed_iInter hR).inter (isClosed_iInter hC)

theorem effective_dyson_absolute_evolution_marginals
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) {a b P : ℝ}
    (hab : a≤b) (hP : 0≤P) (hRows : ∀ t,effectiveTwoMarginals (F t) P) :
    effectiveTwoMarginals (effectiveOrderedEvolution false a F b) (Real.exp (P*(b-a))) := by
  have hNorm (t) : ‖F t‖≤P :=
    signed_operator_absolute_row_column _ hP (hRows t).1 (hRows t).2
  have hS := effective_ordered_dyson_summable false a F hF hP hNorm b
  have hLim : Tendsto (fun k : ℕ=>∑ l∈Finset.range k,orderedLinkDyson false a F (fun _=>1) l b) atTop
      (𝓝 (effectiveOrderedEvolution false a F b)) := hS.hasSum.tendsto_sum_nat
  apply (effective_tm_closed (I:=I) (Real.exp (P*(b-a)))).mem_of_tendsto hLim
  refine Filter.Eventually.of_forall fun k=>?_
  have hHead := effective_left_head_two_marginals F hF k hab hP hRows
  unfold effectiveArmHead at hHead
  simp_rw [effective_ordered_evolution_at_start] at hHead
  apply effective_tm_mono _ hHead
  exact Real.sum_le_exp_of_nonneg (mul_nonneg hP (sub_nonneg.mpr hab)) k

#print axioms effective_dyson_absolute_evolution_marginals
end
end JSP960.TrueFourCycle

