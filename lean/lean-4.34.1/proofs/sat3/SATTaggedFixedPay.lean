module

public import SATTaggedFixed
@[expose] public section

/-! Turn the integer fixed rows into a simultaneous lower bound on their
tangent sum. Each slope is rounded down before multiplication. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Finset Response.SAT
local notation "S" => 1000000000000
local notation "refPrior" => Response.SATModel.Boundary.prior

theorem plane_identity (x y : ℕ) (p q : ℝ) :
    (price₀ x y:ℝ) + (priceₚ x y:ℝ)*S*p + (priceₛ x y:ℝ)*S*q =
      47*10^36*(S*affineCost (1000/47) 0 (ux x) (ux y) 0 p q 0) := by
  unfold price₀ priceₚ priceₛ affineCost cost costP costQ costD ux
  push_cast
  ring

theorem plane_lower {i : ℕ} (hi : i ∈ range 167) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (price₀ (pf i) (qf i):ℝ)/(47*10^36) +
       ((pTail.getD i 0:ℝ)*p + (qTail.getD i 0:ℝ)*q) ≤
       S * affineCost (1000/47) 0 (ux (pf i)) (ux (qf i)) 0 p q 0 := by
  obtain ⟨_,hx,hy⟩ := line_controls hi
  linarith only [mul_le_mul_of_nonneg_right hx hp,mul_le_mul_of_nonneg_right hy hq,
    plane_identity (pf i) (qf i) p q]

def fixed (Γ : ChannelLaw) (i : ℕ) :=
  (pTail.getD i 0:ℝ)*rowP Γ (i+4) + (qTail.getD i 0:ℝ)*unitCost Γ (i+4)

def plane (Γ : ChannelLaw) (i : ℕ) :=
  affineCost (1000/47) 0 (ux (pf i)) (ux (qf i)) 0 (rowP Γ (i+4)) (unitCost Γ (i+4)) 0

theorem fixed_pay {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) (hm : 0.393 ≤ mixed Γ 2 0) :
    (cFixed:ℝ) + ∑ i ∈ range 167, fixed Γ i ≤ S * ∑ i ∈ range 167, plane Γ i := by
  have hp := Int.cast_le (R:=ℝ) |>.mpr line_amount
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_pow,line_sums] at hp
  rw [mul_sum]
  rw [mul_assoc] at hp
  refine le_trans (add_le_add ((le_div_iff₀ (by norm_num : 0 < (47:ℝ)*10^36)).mpr hp) le_rfl) ?_
  rw [Finset.sum_div,← sum_add_distrib]
  exact sum_le_sum fun i hi => plane_lower hi (row_nonneg _ _) (unit_nonneg hc hm (by omega))

#print axioms fixed_pay
end Response.SATSign.Tagged.Packing