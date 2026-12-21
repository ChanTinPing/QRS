module

public import ZigzagProfileParameters
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open FibreRepair.Witness
variable {n c x i : ℕ} {D : ℝ} {upper : Bool}

theorem Parameters.unit (h : Parameters n (c+1) x D upper)
    (hs : ScaleFits (c+1) x) (hi : 1 ≤ i) (hu : i ≤ c) (hl : c ≤ i+slack (c+1)) :
    c ≤ 2*i ∧ priceFloor D c i * i ≤ score x i ∧
    score x i ≤ (capSlope upper - (if i = c then 0 else 0.34))*i := by
  have hh := abs_le.mp (slope_bounds hs hi hu hl n)
  have hi' := Nat.cast_nonneg (α:=ℝ) i
  have hp : localCore n (c+1) x - ((c-i:ℕ):ℝ)*log 2/2 - 0.001 ≥ priceFloor D c i := by
    unfold priceFloor
    linarith only [h.track]
  have hb : c ≤ 2*i := by
    have h1 : (c:ℝ) ≤ i + (slack (c+1):ℝ) := by exact_mod_cast hl
    have h2 := hs.short
    rw [Nat.cast_add,Nat.cast_one] at h2
    exact_mod_cast (show (c:ℝ) ≤ 2*i by linarith only [h1,h2,hi'])
  simp only [Nat.add_sub_cancel] at hh
  refine ⟨hb,by linarith only [hh.1,mul_le_mul_of_nonneg_right hp hi'],?_⟩
  have hz : localCore n (c+1) x - ((c-i:ℕ):ℝ)*log 2/2 + 0.001 ≤
      capSlope upper - (if i = c then 0 else 0.34) := by
    split
    · rename_i he
      rw [he,Nat.sub_self,Nat.cast_zero]
      linarith only [h.price]
    rename_i he
    have he' : (1:ℝ) ≤ (↑(c-i):ℝ) := by exact_mod_cast (show 1 ≤ c-i by omega)
    linarith only [h.price,log_two_gt_d9,mul_le_mul_of_nonneg_right he' base_pos.le]
  linarith only [hh.2,mul_le_mul_of_nonneg_right hz hi']

#print axioms Parameters.unit
end Response.Zigzag.Replica.Profile
