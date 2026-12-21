module

public import SATDotMomentPanels
@[expose] public section

/-! Endpoint rounding for the two factors of the actual QRS kernel.
A pair of checked rational square brackets controls the whole tangent. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Real

theorem positive_sqrt_bracket {a lo hi : ℝ} (ha : 0 ≤ a)
    (hl : 0 ≤ lo) (hh : 0 ≤ hi) (hbr : lo^2 ≤ a ∧ a ≤ hi^2) :
    lo ≤ √a ∧ √a ≤ hi := by
  constructor
  · apply (sq_le_sq₀ hl (sqrt_nonneg _)).mp
    rw [sq_sqrt ha]
    exact hbr.1
  · apply (sq_le_sq₀ (sqrt_nonneg _) hh).mp
    rw [sq_sqrt ha]
    exact hbr.2

theorem lower_p_axis {q p m lo hi : ℝ} (hq : 0 ≤ q)
    (hp : 0 ≤ 1-q*p) (hm : 0 < 1-q*m) (hl : 0 < lo) (hh : 0 < hi)
    (h1 : hi ≤ 1) (hbr : lo^2 ≤ 1-q*m ∧ 1-q*m ≤ hi^2) :
    (1-hi)^2/2+(p-m)*(q/2)*(1/(if p < m then lo else hi)-1) ≤
      (1-√(1-q*p))^2/2 := by
  let t := √(1-q*m)
  have ht : 0 < t := sqrt_pos.mpr hm
  obtain ⟨h₀,h₂⟩ := positive_sqrt_bracket hm.le hl.le hh.le hbr
  change (1-hi)^2/2+(p-m)*(q/2)*(1/(if p < m then lo else hi)-1) ≤ _
  have hB : (1-hi)^2 ≤ (1-t)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr h1) (sub_le_sub_left h₂ _) 2
  have hx : (p-m)*(q/2)*(1/(if p < m then lo else hi)-1) ≤
      (p-m)*(q/2)*(1/t-1) := by
    split_ifs with h
    · have hInv := sub_le_sub_right (one_div_le_one_div_of_le hl h₀) 1
      exact mul_le_mul_of_nonpos_left hInv
        (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (by positivity))
    · have hInv := sub_le_sub_right (one_div_le_one_div_of_le ht h₂) 1
      exact mul_le_mul_of_nonneg_left hInv
        (mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (by positivity))
  refine le_trans ?_ (square_root_tangent hp hm)
  change _ ≤ (1-t)^2/2+(p-m)*(q/2)*(1/t-1)
  linarith only [hB,hx]

theorem lower_x_axis {y x m lo hi : ℝ} (hy : 0 ≤ y)
    (hx : 0 < 1-y*x) (hm : 0 < 1-y*m) (hl : 0 < lo) (hh : 0 < hi)
    (hbr : lo^2 ≤ 1-y*m ∧ 1-y*m ≤ hi^2) :
    1/hi+(x-m)*(y/(2*(if x < m then lo else hi)^3)) ≤ 1/√(1-y*x) := by
  let t := √(1-y*m)
  have ht : 0 < t := sqrt_pos.mpr hm
  obtain ⟨h₀,h₂⟩ := positive_sqrt_bracket hm.le hl.le hh.le hbr
  have hB := one_div_le_one_div_of_le ht h₂
  have hd : (x-m)*(y/(2*(if x < m then lo else hi)^3)) ≤
      (x-m)*(y/(2*t^3)) := by
    split_ifs with h
    · exact mul_le_mul_of_nonpos_left
        (div_le_div_of_nonneg_left hy (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le h₀ 3) (by norm_num)))
        (by linarith only [h])
    · exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hy (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h₂ 3) (by norm_num)))
        (sub_nonneg.mpr (le_of_not_gt h))
  refine le_trans ?_ (inverse_root_tangent hx hm)
  change _ ≤ 1/t+(x-m)*(y/(2*t^3))
  linarith only [hB,hd]

#print axioms positive_sqrt_bracket
#print axioms lower_p_axis
#print axioms lower_x_axis
end Response.SATSign.DotMoment
