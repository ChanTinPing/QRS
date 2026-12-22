module

public import TrueFourCycleEffectiveMixedGrowthOccupied
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set MeasureTheory Finset Filter
open scoped BigOperators Interval
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_operator_matrix_negate (F : EffectiveEucEnd I) :
    effectiveOperatorMatrix (-F) = -effectiveOperatorMatrix F := by
  ext i j
  exact (effectiveOpEntryCLM i j).map_neg F

theorem effective_neg_field_left_order_nonnegative
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F)
    {a b : ℝ} (hab : a≤b) (hPos : ∀ t∈Icc a b,∀ i j,0≤effectiveOperatorMatrix (F t) i j)
    (k : ℕ) (i j : I) :
    0≤effectiveOperatorMatrix (orderedLinkDyson false a (fun t=>-F t) (fun _=>1) k b) i j := by
  induction k generalizing b i j with
  | zero =>
    have h1 : effectiveOperatorMatrix (1 : EffectiveEucEnd I) = 1 := by
      rw [←map_one (effectiveMatrixCLM (I:=I)),effective_operator_matrix_clm]
    simp only [orderedLinkDyson,h1,Matrix.one_apply]
    split <;> norm_num
  | succ k ih =>
    rw [effective_ordered_dyson_matrix_recurrence false a (fun t=>-F t) (fun _=>1)
      hF.neg continuous_const k b i j]
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg hab
    intro s hs
    simp only [Bool.false_eq_true,ite_false,effective_operator_matrix_negate,neg_mul,Matrix.neg_apply,neg_neg]
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _=>mul_nonneg (hPos s hs i l)
      (ih hs.1 (fun t ht=>hPos t ⟨ht.1,ht.2.trans hs.2⟩) l j)

theorem effective_neg_field_arm_head_le_total_entry
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) {a b p : ℝ}
    (hab : a≤b) (hp : 0≤p) (hFb : ∀ t,‖F t‖≤p)
    (hPos : ∀ t∈Icc a b,∀ i j,0≤effectiveOperatorMatrix (F t) i j)
    (k : ℕ) (i j : I) :
    effectiveArmHead (fun t=>-F t) false k a b i j≤
      effectiveArmTotal (fun t=>-F t) false a b i j := by
  let G := fun t=>-F t
  let f := fun l=>orderedLinkDyson false a G (fun _=>1) l b
  have hs := effective_ordered_dyson_summable false a G hF.neg hp
    (fun t=>by simpa [G] using hFb t) b
  let E := effectiveOpEntryCLM i j
  unfold effectiveArmHead effectiveArmTotal
  change E (∑ l ∈ Finset.range k,orderedLinkDyson false a G
       (fun _=>effectiveOrderedEvolution false a G a) l b) ≤ E (effectiveOrderedEvolution false a G b)
  rw [effective_ordered_evolution_at_start]
  change E (∑ l ∈ Finset.range k,f l)≤E (∑' l,f l)
  rw [map_sum,E.map_tsum hs]
  exact (hs.map E E.continuous).sum_le_tsum _ (fun l _=>effective_neg_field_left_order_nonnegative F hF hab hPos l i j)

#print axioms effective_neg_field_arm_head_le_total_entry
end
end JSP960.TrueFourCycle

