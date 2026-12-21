module

public import Response.Regular.MeshNorm
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
@[expose] public section

open Real Finset Matrix MeasureTheory
open scoped Matrix MatrixOrder
noncomputable section
namespace Response.Regular.Mesh
variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem bell_integral :
    (∫ x : J → ℝ, bell (1/2) x) = √(2*π)^Fintype.card J := by
  have t := integral_fintype_prod_eq_prod (ι:=J) (μ:=fun _ => volume) (E:=fun _ => ℝ)
    (fun _ x => exp (-(1/2)*x^2))
  simp only [← exp_sum,← mul_sum,integral_gaussian,prod_const,card_univ] at t
  rw [show π/(1/2) = 2*π by ring] at t
  exact t

theorem transport (U : Matrix J J ℝ) (pos : 0 < U.det) :
    (∫ x, bell (1/2) (U *ᵥ x)) = (U.det)⁻¹ * √(2*π)^Fintype.card J := by
  have m := (Matrix.mulVecLin U).continuous_of_finiteDimensional.measurable
  have b : Continuous (bell (J:=J) (1/2)) := by unfold bell; fun_prop
  have t := integral_map m.aemeasurable (b.aestronglyMeasurable (μ:=Measure.map (Matrix.mulVecLin U) volume))
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi pos.ne',integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),abs_of_pos (inv_pos.mpr pos),
    smul_eq_mul,bell_integral] at t
  exact t.symm

theorem factor {Q : Matrix J J ℝ} (pos : Q.PosDef) :
    ∃ U : Matrix J J ℝ, Uᴴ * U = Q ∧ U.det = √Q.det := by
  have h := Matrix.nonneg_iff_posSemidef.mpr pos.posSemidef
  have hp := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  refine ⟨CFC.sqrt Q,?_,?_⟩
  · rw [hp.isHermitian.eq,CFC.sqrt_mul_sqrt_self Q]
  rw [pos.posSemidef.det_sqrt,RCLike.sqrt_of_nonneg pos.det_pos.le]
  rfl

theorem gaussian {Q : Matrix J J ℝ} (pos : Q.PosDef) :
    (∫ x, exp (-(x ⬝ᵥ Q *ᵥ x)/2)) = (√Q.det)⁻¹ * √(2*π)^Fintype.card J := by
  obtain ⟨U,eq,e⟩ := factor pos
  rw [← e,← transport U (by rw [e]; exact sqrt_pos.mpr pos.det_pos)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← eq,← mulVec_mulVec,dotProduct_mulVec,conjTranspose_eq_transpose_of_trivial,
    vecMul_transpose,bell]
  simp only [dotProduct,sq]
  congr 1
  ring

end Response.Regular.Mesh
