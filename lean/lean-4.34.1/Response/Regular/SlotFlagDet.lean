module

public import Response.Regular.SlotFlag
public import Response.Regular.Trace
@[expose] public section

open Real Finset Matrix
open scoped Matrix Kronecker
noncomputable section
namespace Response.Regular.Slot
variable {J : Type} [Fintype J] [DecidableEq J]

theorem conjugate (M U V : Matrix J J ℝ) (hu : V*U = 1) (s : ℝ) :
    (1-s • (U*M*V)).det = (1-s • M).det := by
  rw [← Matrix.smul_mul,det_one_sub_mul_comm,Matrix.mul_smul,← Matrix.mul_assoc,
    hu,Matrix.one_mul]

variable {M : Matrix J J ℝ} {x : J → ℝ} (F : Flag M x)
include F

theorem Flag.det (s : ℝ) : (1-s • M).det = ∏ i, (1-s*x i) := by
  have inv := Matrix.nonsing_inv_mul F.basis
    ((Matrix.isUnit_iff_isUnit_det F.basis).mp F.basis_unit)
  rw [← conjugate M _ _ inv s]
  exact (F.ordered.shift_det s).trans (by simp only [F.diag])

theorem Flag.pair (s : ℝ) : (1-s • (M ⊗ₖ M)).det = pairDet s x := by
  have inv := Matrix.nonsing_inv_mul F.basis
    ((Matrix.isUnit_iff_isUnit_det F.basis).mp F.basis_unit)
  have both : (F.basis⁻¹ ⊗ₖ F.basis⁻¹) * (F.basis ⊗ₖ F.basis) = 1 := by
    rw [← mul_kronecker_mul,inv,one_kronecker_one]
  rw [← conjugate _ _ _ both s,← mul_kronecker_mul,← mul_kronecker_mul]
  exact (F.ordered.tensor.shift_det s).trans (by
    simp only [Fintype.prod_prod_type,kronecker_apply,
      F.diag,pairDet,mul_assoc])

theorem Flag.trace (n : ℕ) :
    Matrix.trace (M^(n+1)) = traceExcess x n := by
  have inv := Matrix.nonsing_inv_mul F.basis
    ((Matrix.isUnit_iff_isUnit_det F.basis).mp F.basis_unit)
  have eq : F.tri^(n+1) = F.basis * M^(n+1) * F.basis⁻¹ := by
    induction n with
    | zero => simp [tri]
    | succ n ih =>
      rw [pow_succ F.tri,ih,pow_succ M (n+1)]
      unfold tri
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.basis⁻¹ F.basis,inv,Matrix.one_mul]
  rw [← Matrix.one_mul (M ^ _),← inv,Matrix.mul_assoc,← Matrix.trace_mul_comm,← eq]
  simp only [Matrix.trace,Matrix.diag_apply,(F.ordered.powers _).2,F.diag,traceExcess]

end Response.Regular.Slot
