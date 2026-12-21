module

public import Response.Regular.Locator
public import Response.Regular.Quantitative
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem ratio_series {m : ℝ} (hm : 2 ≤ m) :
    1/(2*m) ≤ log (ratio m) ∧
      |log (ratio m)-(m⁻¹-m⁻¹^2/2)| ≤ 3*m⁻¹^3 := by
  have a : 0 < m := by linarith
  let t := m⁻¹
  have b : 0 < t := by unfold t; positivity
  have c : t ≤ 1/2 := by unfold t; rw [inv_eq_one_div]; field_simp; linarith
  let x := t - t^2
  have l : 0 ≤ x := by unfold x; nlinarith
  have u : x ≤ t := sub_le_self _ (sq_nonneg _)
  have p : 0 < 1-x := by linarith
  have e : ratio m = (1-x)⁻¹ := by
    have h : 0 < m^2-m+1 := by nlinarith
    unfold ratio x t
    field_simp
    ring
  rw [e,log_inv]
  constructor
  · have h := log_le_sub_one_of_pos p
    rw [show 1/(2*m) = t/2 by unfold t; field_simp]
    have : t/2 ≤ x := by unfold x; nlinarith
    linarith
  · have h := abs_log_sub_add_sum_range_le
      (show |x| < 1 by rw [abs_of_nonneg l]; linarith) 2
    norm_num [Finset.sum_range_succ,abs_of_nonneg l] at h
    have r : x^3/(1-x) ≤ 2*t^3 := by
      apply (div_le_iff₀ p).mpr
      have g := pow_le_pow_left₀ l u 3
      nlinarith only [g,mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-x by linarith)
        (pow_nonneg b.le 3)]
    obtain ⟨lo,hi⟩ := abs_le.mp (h.trans r)
    have q : 0 ≤ t^4 := by positivity
    have y : t^4 ≤ t^3 := pow_le_pow_of_le_one b.le (by linarith) (by norm_num)
    change |-log (1-x) - (t-t^2/2)| ≤ 3*t^3
    have err : x+x^2/2 = t-t^2/2-t^3+t^4/2 := by unfold x; ring
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem ratio_inverse {m : ℝ} (hm : 2 ≤ m) :
    |2/log (ratio m) - (2*m+1)| ≤ 20/m := by
  obtain ⟨l,h⟩ := ratio_series hm
  have a : 0 < m := by linarith
  have b : 0 < log (ratio m) := (by positivity : 0 < 1/(2*m)).trans_le l
  have c := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*m+1)
  rw [← abs_of_nonneg (show 0 ≤ 2*m+1 by positivity),← abs_mul] at c
  have e : (2*m+1)*(log (ratio m)-(m⁻¹-m⁻¹^2/2)) =
      (2*m+1)*log (ratio m)-2+1/(2*m^2) := by field_simp; ring
  rw [e,abs_of_nonneg (show 0 ≤ 2*m+1 by positivity)] at c
  have u : (2*m+1)*(3*m⁻¹^3) ≤ 9/m^2 := by field_simp; nlinarith
  have v : 10/m^2 ≤ (20/m)*log (ratio m) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left l (show 0 ≤ 20/m by positivity))
    field_simp; ring
  obtain ⟨p,q⟩ := abs_le.mp (c.trans u)
  rw [show 2/log (ratio m)-(2*m+1) = (2-(2*m+1)*log (ratio m))/log (ratio m)
    by field_simp,abs_div,abs_of_pos b,div_le_iff₀ b]
  have g : 1/(2*m^2) ≤ 1/m^2 := by field_simp; nlinarith
  have h₁ : 0 ≤ (2*m^2)⁻¹ := by positivity
  have h₂ : 0 ≤ (m^2)⁻¹ := by positivity
  simp only [div_eq_mul_inv] at p q v g ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Response.Regular
