module

public import TrueFourCycleEffectiveSignedPrefixNativeLife
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

def effectiveNativeRimMatrix (g : Graph) (u : GraphVertex g) (h : ℝ)
    (θ : CutEdge g→ℝ→ℝ) (t : ℝ) :
    Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ :=
  fun x y=>effectivePhysicalLink g u h x y*effectivePhysicalRimRatio g u θ t x y

theorem effective_native_rim_matrix_continuous (g : Graph) (u : GraphVertex g) (h : ℝ)
    (θ : CutEdge g→ℝ→ℝ) (hθ : ∀ e,Continuous (θ e)) :
    Continuous (effectiveNativeRimMatrix g u h θ) := by
  exact continuous_pi fun x=>continuous_pi fun y=>continuous_const.mul
    (effective_physical_rim_ratio_continuous g u θ hθ x y)

theorem effective_native_rim_matrix_as_weight (g : Graph) (u : GraphVertex g) (h : ℝ)
    (θ : CutEdge g→ℝ→ℝ) (t : ℝ) (x y : effectivePhysicalSpoke g u) :
    effectiveNativeRimMatrix g u h θ t x y * θ y.1 t =
      effectiveWeightedLink (effectivePhysicalLink g u h) (effectivePhysicalArrivalRatio g u θ t)
        (effectivePhysicalRimRatio g u θ t) x y := by
  unfold effectiveNativeRimMatrix effectiveWeightedLink effectivePhysicalArrivalRatio
  ring

theorem effective_native_rim_matrix_cap (g : Graph) (u : GraphVertex g) (h : ℝ)
    (θ : CutEdge g→ℝ→ℝ) (t : ℝ) (hθ : ∀ e,1/2≤θ e t)
    {B : ℝ}
    (hW : effectiveTwoMarginals (effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
      (effectiveWeightedLink (effectivePhysicalLink g u h) (effectivePhysicalArrivalRatio g u θ t)
        (effectivePhysicalRimRatio g u θ t))) B) :
    (∀ x,rowAbs (effectiveNativeRimMatrix g u h θ t) x≤2*B) ∧
      ∀ y,columnAbs (effectiveNativeRimMatrix g u h θ t) y≤2*B := by
  let W := effectiveWeightedLink (effectivePhysicalLink g u h) (effectivePhysicalArrivalRatio g u θ t)
      (effectivePhysicalRimRatio g u θ t)
  let R := effectiveNativeRimMatrix g u h θ t
  have hEnt (x y) : |R x y|≤2*|W x y| := by
    rw [show W x y=R x y*θ y.1 t from (effective_native_rim_matrix_as_weight g u h θ t x y).symm,
      abs_mul,abs_of_nonneg (show 0≤θ y.1 t by linarith [hθ y.1])]
    nlinarith only [mul_le_mul_of_nonneg_left (hθ y.1) (abs_nonneg (R x y))]
  unfold effectiveTwoMarginals at hW
  rw [effective_operator_matrix_clm] at hW
  constructor
  · intro x
    unfold rowAbs
    exact (Finset.sum_le_sum (s:=univ) (fun y _=>hEnt x y)).trans
      (by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hW.1 x) (by norm_num))
  · intro y
    unfold columnAbs
    exact (Finset.sum_le_sum (s:=univ) (fun x _=>hEnt x y)).trans
      (by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hW.2 y) (by norm_num))

#print axioms effective_native_rim_matrix_cap
end
end JSP960.TrueFourCycle

