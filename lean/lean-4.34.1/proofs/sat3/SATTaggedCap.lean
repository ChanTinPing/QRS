module

public import SATTaggedPeak
public import SATTaggedCover
public import SATTaggedDual
@[expose] public section

/-! The negative price is replaced by a lower approximation to the
positive unit cost. Its coefficient must be rounded *upwards*. -/
namespace Response.SATSign.Tagged.Packing
open Response.SAT Set Finset
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior

def capCheck (A T i u : ℕ) := decide (
    302*(if i = 0 then A else T) ≤ 10000*u ∨
    302*640018*4291995953^2*i^i ≤ u*10^17*(i+1)^(i+1))

theorem cap_sound {A T i u : ℕ} (h : capCheck A T i u = true)
    {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (ha : R Γ 0 ≤ ux A) (ht : R Γ 1 ≤ ux T) :
    0.0302*R Γ i ≤ ux u := by
  rw [capCheck,decide_eq_true_eq] at h
  rcases h with h|h
  · have he : R Γ i ≤ ux (if i = 0 then A else T) := by
      split
      next he => rwa [he]
      next he => exact (Ranti Γ (by omega : 1 ≤ i)).trans ht
    have h' := Nat.cast_le (α:=ℝ) |>.mpr h
    simp only [Nat.cast_mul,Nat.cast_ofNat] at h'
    simp only [ux,Nat.cast_ofNat] at he ⊢
    linarith only [h',he]
  · have h' := Nat.cast_le (α:=ℝ) |>.mpr h
    push_cast at h'
    refine le_trans (mul_le_mul_of_nonneg_left (peak_cap hc i) (by norm_num : (0:ℝ) ≤ 0.0302)) ?_
    unfold peak ux
    rw [Nat.cast_ofNat]
    field_simp
    linarith only [h']

theorem cost_pay {A T i u : ℕ} (h : capCheck A T i u = true)
    {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) (hm : 0.393 ≤ mixed Γ 2 0)
    (ha : R Γ 0 ≤ ux A) (ht : R Γ 1 ≤ ux T)
    {q : ℕ} {t : ℝ} (ht' : (q:ℝ) ≤ t) :
    (q:ℝ) * (B Γ i - (u:ℝ)/10^12*D Γ i) ≤ t*unitCost Γ (i+1) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
    (mul_le_mul_of_nonneg_right ht' (unit_nonneg hc hm (Nat.succ_pos i)))
  refine sub_le_sub le_rfl (mul_le_mul_of_nonneg_right ?_ (highBlueR_nonneg rate_pos.le Γ _ _))
  simpa only [R,r,ux,Nat.cast_ofNat,show (10:ℝ)^12=1000000000000 by norm_num] using
    cap_sound h hc ha ht

#print axioms cost_pay
end Response.SATSign.Tagged.Packing