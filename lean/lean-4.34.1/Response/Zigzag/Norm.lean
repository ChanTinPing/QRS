module

public import Response.Zigzag.Offer
public import Response.Zigzag.Unit
public import Response.Zigzag.Row
@[expose] public section
open Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}

theorem sharp_interval (X : Graph n → ℝ) (A : Finset (Graph n))
    {d z t : ℝ} (hd : 0 < d)
    (hp : (∑ s : Label n b, ∑ u, overlap s u) ≤
      (n.choose b:ℝ) * (2 * (2:ℝ)^(b.choose 2)))
    (h : (hits X A z t).card * ((2:ℝ)^(b.choose 2) * d) ≤
      2 * 2^(b.choose 2) * (t+2) * ∑ G : Graph n, |(count b G:ℝ) - expected n b|) :
    (fraction (hits X A z t))^2 ≤ 8 * ((t+2)/d)^2 * expected n b := by
  let Y (G : Graph n) := (2:ℝ)^(b.choose 2) * ((count b G:ℝ)-expected n b)
  have hb : (hits X A z t).card * ((2:ℝ)^(b.choose 2) * d) ≤
      (2*(t+2)) * ∑ G : Graph n, |Y G| := by
    simp only [Y,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(b.choose 2)),← mul_sum]
    convert h using 1
    ring
  have hc := sum_mul_sq_le_sq_mul_sq (R := ℝ) univ (fun _ => (1:ℝ)) (fun G => |Y G|)
  simp only [one_mul,one_pow,sq_abs,sum_const,card_univ,nsmul_eq_mul,mul_one,Y,variance] at hc
  have he := (pow_le_pow_left₀ (by positivity) hb 2)
  rw [mul_pow (2*(t+2))] at he
  have ha := he.trans (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity))) (sq_nonneg _))
  unfold fraction expected
  field_simp
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(b.choose 2))
  linarith only [ha]
end Response.Zigzag
