module

public import SATMidModes
public import SATSelectedNullCountEnergy
@[expose] public section

/-! Identify the countwise projection of the true squared defect with
the diagonal subspace of the Hilbert moment lattice. -/

noncomputable section
namespace Response.SATSign.Middle
open SAT
open Finset
open scoped RealInnerProductSpace

def eta (k t : ℕ) := Real.sqrt (nullCountWeight (k+2) t)
def axisCoeff (z : Space) (k : ℕ) := ∑ t ∈ range (k+1), eta k t*z (index k t)
def energy (z : Space) (k : ℕ) := ∑ t ∈ range (k+1), z (index k t)^2

private theorem eta_total (k : ℕ) : ∑ t ∈ range (k+1), eta k t ^ 2 = 1 := by
  have he (t : ℕ) : eta k t ^ 2 = nullCountWeight (k+2) t :=
    Real.sq_sqrt (nullCountWeight_bounds (by omega : 2 ≤ k+2) _).1
  simp only [he]
  simpa only [show k+2-1=k+1 by omega] using nullCountWeight_total (show 2 ≤ k+2 by omega)

private def normalizer (k : ℕ) : ℝ :=
  Real.sqrt (((k+2:ℕ):ℝ)*(((k+2:ℕ):ℝ)-1)*(((k+2:ℕ):ℝ)+1)/3)

private theorem eta_eq {k t : ℕ} (ht : t ∈ range (k+1)) :
    eta k t = ampl (k-t) / normalizer k := by
  have h := mem_range.mp ht
  change Real.sqrt ((((k+2-t:ℕ):ℝ)*((k+2-t-1:ℕ):ℝ))/
    (((k+2:ℕ):ℝ)*(((k+2:ℕ):ℝ)-1)*(((k+2:ℕ):ℝ)+1)/3)) = _
  rw [Real.sqrt_div (by positivity),show k+2-t-1=k-t+1 by omega,show k+2-t=k-t+2 by omega]
  simp only [ampl,normalizer,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

variable {z w : Space}

theorem axisCoeff_off (hw : w ∈ off) (k : ℕ) : axisCoeff w k = 0 := by
  have he := (off_row w).mp hw k
  rw [← zero_div (normalizer k),← he,row,Finset.sum_div]
  apply sum_congr rfl
  intro t ht
  rw [eta_eq ht,div_mul_eq_mul_div,mul_comm]

private theorem central_ratio (hz : z ∈ central) (k : ℕ) {t u : ℕ}
    (ht : t ∈ range (k+1)) (hu : u ∈ range (k+1)) :
    z (index k t)*eta k u = z (index k u)*eta k t := by
  let y : Space := lp.single 2 (index k t) (eta k u) - lp.single 2 (index k u) (eta k t)
  have hy : y ∈ off := by
    rw [off_iff]
    intro p
    unfold y
    rw [inner_sub_left,lp.inner_single_left,lp.inner_single_left,
      Real.inner_apply,Real.inner_apply,axis_coord,axis_coord,index_degree ht,index_degree hu,
      eta_eq ht,eta_eq hu]
    simp only [index]
    ring
  have h := (off.mem_orthogonal' z).mp hz y hy
  unfold y at h
  rwa [inner_sub_right,lp.inner_single_right,lp.inner_single_right,Real.inner_apply,
    Real.inner_apply,sub_eq_zero] at h

theorem central_coord (hz : z ∈ central) {k t : ℕ} (ht : t ∈ range (k+1)) :
    z (index k t) = eta k t * axisCoeff z k := by
  calc
    _ = z (index k t) * ∑ u ∈ range (k+1), eta k u ^ 2 := by rw [eta_total,mul_one]
    _ = _ := by
      rw [axisCoeff,Finset.mul_sum,Finset.mul_sum]
      apply sum_congr rfl
      intro u hu
      rw [sq,← mul_assoc,central_ratio hz k ht hu]
      ring

theorem axisCoeff_sq (hz : z ∈ central) (hw : w ∈ off) (k : ℕ) :
    axisCoeff (z+w) k ^ 2 = energy z k := by
  have he : axisCoeff (z+w) k = axisCoeff z k + axisCoeff w k := by
    simp only [axisCoeff,FunLike.coe_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  rw [he,axisCoeff_off hw,add_zero]
  calc
    _ = (∑ t ∈ range (k+1), eta k t ^ 2)*axisCoeff z k ^ 2 := by rw [eta_total,one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun _ ht => by rw [central_coord hz ht,mul_pow]

theorem energy_add (hz : z ∈ central) (hw : w ∈ off) (k : ℕ) :
    energy (z+w) k = energy z k + energy w k := by
  have hh : (∑ t ∈ range (k+1), 2 * z (index k t) * w (index k t)) = 0 := by
    rw [← mul_zero (2*axisCoeff z k),← axisCoeff_off hw k,show axisCoeff w k = ∑ t ∈ range (k+1), eta k t*w (index k t) from rfl,
      Finset.mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [central_coord hz ht]
    ring
  simp only [energy,FunLike.coe_add,Pi.add_apply,add_sq,Finset.sum_add_distrib,hh,add_zero]

end Response.SATSign.Middle
