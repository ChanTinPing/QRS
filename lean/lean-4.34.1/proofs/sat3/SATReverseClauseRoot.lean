module

public import SATReverseOddResampleSum
@[expose] public section

/-! The actual clause root keeps one independent variable sibling and
reads the product. One marked path lies in exactly one of its
two child halves. This lifts both variable-root parities with their
original Poisson laws, not a conditioned-branch approximation. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set Finset MeasureTheory Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

abbrev physicalSiblingScalar : Measure UnitInterval := Boundary.prior.toMeasure

def clausePairedResample (n : ℕ) : ℝ≥0∞ :=
  2*(∫⁻ b, ∑' s : BareShape n,actualShapeMass n s *
    ∑ l : ShapeLeaves n s,
      singleLeafFee physicalSiblingScalar (fun x => b.val*fixedRootScalar n s x) l
    ∂physicalSiblingScalar)

def clauseOddResample (n : ℕ) : ℝ≥0∞ :=
  2*(∫⁻ b,∑' s : BareShape (n+1),actualShapeMass (n+1) s *
    ∑ j : OddLeafAddress n s,
      doubleLeafFee physicalSiblingScalar (fun x => b.val*fixedRootScalar (n+1) s x)
        (oddLeafPair n s (j,false)) (oddLeafPair n s (j,true))
    ∂physicalSiblingScalar)

theorem singleLeafFee_thin {I : Type} [Fintype I]
    {F : (I→UnitInterval)→ℝ} (hF : ∀ x,F x∈Set.Icc 0 1) (b : UnitInterval) (i : I) :
    singleLeafFee physicalSiblingScalar (fun x => b.val*F x) i≤
      singleLeafFee physicalSiblingScalar F i := by
  unfold singleLeafFee
  refine lintegral_mono (fun p => ENNReal.ofReal_le_ofReal ?_)
  exact bernRootSq_thin_nonexpansive (hF _) (hF _) b.property

theorem doubleLeafFee_thin {I : Type} [Fintype I]
    {F : (I→UnitInterval)→ℝ} (hF : ∀ x,F x∈Set.Icc 0 1) (b : UnitInterval) (i j : I) :
    doubleLeafFee physicalSiblingScalar (fun x => b.val*F x) i j≤
      doubleLeafFee physicalSiblingScalar F i j := by
  unfold doubleLeafFee
  refine lintegral_mono (fun p => ENNReal.ofReal_le_ofReal ?_)
  exact bernRootSq_thin_nonexpansive (hF _) (hF _) b.property

theorem clausePairedResample_bound (n : ℕ) :
    clausePairedResample n≤2*actualPairedResample_byShape n := by
  unfold clausePairedResample
  apply mul_le_mul' le_rfl
  refine (lintegral_mono (g:=fun _ => actualPairedResample_byShape n) (fun b => ?_)).trans_eq ?_
  swap
  · rw [lintegral_const]
    change _*(Boundary.prior.toMeasure Set.univ)=_
    simp
  unfold actualPairedResample_byShape
  exact (_root_.tsum_le_tsum (α := ENNReal)) (fun s => mul_le_mul' le_rfl
    (Finset.sum_le_sum (fun l _ => singleLeafFee_thin
      (fun x => (windowField n (fixedWindow n s x)).property) b l)))

theorem clauseOddResample_bound (n : ℕ) :
    clauseOddResample n≤2*actualOddResample n := by
  unfold clauseOddResample
  apply mul_le_mul' le_rfl
  refine (lintegral_mono (g:=fun _ => actualOddResample n) (fun b => ?_)).trans_eq ?_
  swap
  · rw [lintegral_const]
    change _*(Boundary.prior.toMeasure Set.univ)=_
    simp
  unfold actualOddResample
  exact (_root_.tsum_le_tsum (α := ENNReal)) (fun s => mul_le_mul' le_rfl
    (Finset.sum_le_sum (fun j _ => doubleLeafFee_thin
      (fun x => (windowField (n+1) (fixedWindow (n+1) s x)).property) b
      (oddLeafPair n s (j,false)) (oddLeafPair n s (j,true)))))

theorem actual_four_bare_bills_finite :
    (∑' n,actualPairedResample_byShape n)≠∞ ∧
    (∑' n,actualOddResample n)≠∞ ∧
    (∑' n,clausePairedResample n)≠∞ ∧
    (∑' n,clauseOddResample n)≠∞ := by
  obtain ⟨C,hC,h⟩ := actualPairedResample_geometric
  let g := fun n : ℕ => C*(999/1000:ℝ)^n
  have hG (n : ℕ) : 0≤g n := mul_nonneg hC (pow_nonneg (by norm_num) _)
  have hgs : Summable g := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤999/1000)
    (by norm_num : (999/1000:ℝ)<1)).mul_left C
  have hP (n : ℕ) : actualPairedResample_byShape n≤ENNReal.ofReal (g n) := by
    rw [pairedResample_byShape_eq,actualNamedPairedResample_eq]
    exact h n
  have hp : (∑' n, actualPairedResample_byShape n)≠∞ := by
    apply ne_of_lt
    refine ((_root_.tsum_le_tsum (α := ENNReal)) hP).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg hG hgs]
    exact ENNReal.ofReal_lt_top
  have hP' : (∑' n,actualPairedResample_byShape (n+1))≠∞ := by
    apply ne_of_lt
    refine ((_root_.tsum_le_tsum (α := ENNReal)) (fun n => hP (n+1))).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hG (n+1))
      ((summable_nat_add_iff 1).mpr hgs)]
    exact ENNReal.ofReal_lt_top
  have lift {f g : ℕ→ℝ≥0∞} (hf : (∑' n,f n)≠∞) (hg : ∀ n,g n≤2*f n) :
      (∑' n,g n)≠∞ := by
    have he := (_root_.tsum_le_tsum (α := ENNReal)) hg
    rw [ENNReal.tsum_mul_left] at he
    exact ne_of_lt (he.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_ne_top.lt_top hf.lt_top))
  have ho := lift hP' actualOddResample_bound
  exact ⟨hp,ho,lift hp clausePairedResample_bound,lift ho clauseOddResample_bound⟩

#print axioms clausePairedResample_bound
#print axioms clauseOddResample_bound
#print axioms actual_four_bare_bills_finite
end Response.SATModel.ReverseReport

