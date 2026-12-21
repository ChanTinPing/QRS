module

public import SATDotRayPhysical
public import SATDotNorthMinusPerspective
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

/-! Row generating function at every point of the *closed* unit
interval. The denominator is separated from zero by each fixed arm. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Perspective
open Response.ER (UnitInterval)
open Finset Atom

variable {v : ℝ}

theorem bin_sum (hv : 0 ≤ v ∧ v < 1) (z : UnitInterval) (k : ℕ) :
    HasSum (fun n => bin v n k * z.val^n)
      ((d v z)⁻¹ * (z.val/d v z)^k) := by
  have hr : ‖v*z.val‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hv.1 z.property.1)]
    exact (mul_le_of_le_one_right hv.1 z.property.2).trans_lt hv.2
  rw [← hasSum_nat_add_iff' k]
  convert! (hasSum_choose_mul_geometric_of_norm_lt_one k hr).mul_left (z.val^k) using 1
  · funext n
    dsimp only [bin]
    rw [Nat.add_sub_cancel,pow_add,mul_pow]
    ring
  · rw [sum_eq_zero (fun i hi => by rw [bin_over (mem_range.mp hi),zero_mul]),sub_zero]
    unfold d
    rw [pow_succ,div_pow,one_div,mul_inv,div_eq_mul_inv]
    ring

theorem inner_sum (hv : 0 ≤ v ∧ v < 1) (z : UnitInterval) (k : ℕ) :
    HasSum (fun n => Atom.inner v n k * z.val^n)
      (d v z * (z.val/d v z)^k) := by
  rw [← hasSum_nat_add_iff' 2,sum_range_succ,sum_range_one]
  have hp := d_pos hv z
  match k with
  | 0 =>
    simp only [Atom.inner,ite_true,pow_zero,pow_one,mul_one,zero_mul]
    rw [show d v z - (1 + -v*z.val) = 0 by unfold d; ring]
    exact hasSum_zero
  | 1 =>
    rw [pow_one,mul_div_cancel₀ _ hp.ne']
    simp [Atom.inner]
  | k+2 =>
    convert! (bin_sum hv z k).mul_right (z.val^2) using 1
    · funext n
      simp only [Atom.inner,pow_add,mul_assoc]
    · simp [Atom.inner,pow_add,div_pow]
      field_simp

theorem series_sum {L : ℕ → ℕ → ℝ} (hv : 0 ≤ v ∧ v < 1)
    (z : UnitInterval) (p : ℝ) (s : ℕ)
    (h : ∀ k, HasSum (fun n => L n k * z.val^n) (p * (z.val/d v z)^k)) :
    HasSum (fun n => coeff L v v (-v) s n * z.val^n)
      (v^s * (p * x v z^s)) := by
  have hp := d_pos hv z
  have he : (-v + v*v)*(z.val/d v z)+v = v*x v z := by
    unfold x
    field_simp
    unfold d
    ring
  have hh : HasSum
      (fun n => ∑ k ∈ range (s+1), bin v s k * (-v + v*v)^k * (L n k * z.val^n))
      (∑ k ∈ range (s+1),bin v s k * (-v + v*v)^k * (p*(z.val/d v z)^k)) :=
    hasSum_sum fun k _ => (h k).mul_left _
  convert! hh using 1
  · funext n
    simp only [coeff,expand,sum_mul,mul_assoc]
  · calc
      _ = p * ((-v+v*v)*(z.val/d v z)+v)^s := by rw [he,mul_pow]; ring
      _ = _ := by
        rw [add_pow,mul_sum]
        apply sum_congr rfl
        intro k _
        rw [bin,mul_pow]
        ring

theorem f_sum (hv : 0 ≤ v ∧ v < 1) (z : UnitInterval) (s : ℕ) :
    HasSum (fun n => coeff (Atom.inner v) v v (-v) s n * z.val^n)
      (v^s * F v s z) := series_sum hv z _ s (inner_sum hv z)

theorem price_sum (hv : 0 ≤ v ∧ v < 1) (z : UnitInterval) (t : ℕ) :
    HasSum (fun n => coeff (bin v) v v (-v) t n * z.val^n)
      (v^t * price v t z) := by
  simpa only [price,div_eq_mul_inv,mul_comm (d v z)⁻¹] using
    series_sum hv z _ t (bin_sum hv z)

#print axioms f_sum
#print axioms price_sum
end Response.SATSign.Middle.NorthFinite.Perspective
