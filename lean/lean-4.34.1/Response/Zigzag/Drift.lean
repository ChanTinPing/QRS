module

public import Response.Zigzag.Covar
public import Response.Zigzag.Anti
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}

theorem interval (X : Graph n → ℝ) (A : Finset (Graph n)) {d z h : ℝ}
    (hh : 0 ≤ h) (hd : 0 ≤ d)
    (hm : ∀ G (i : Label n b), X G ≤ X (plant G i))
    (hg : ∀ G ∈ A, d ≤ ∑ i : Label n b, min 1 (X (plant G i)-X G)) :
    ((hits X A z h).card * d)^2 ≤
      ((h+1) * Fintype.card (Graph n))^2 * ∑ s : Label n b, ∑ t : Label n b, overlap s t := by
  have ha := anti (z := z) X A hh hm hg
  let Y (G : Graph n) := (2:ℝ)^(b.choose 2) * ((count b G:ℝ)-expected n b)
  have hb : (hits X A z h).card * d ≤ (h+1) * ∑ G : Graph n, |Y G| := by
    simp only [Y,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(b.choose 2)),← mul_sum]
    rw [← mul_assoc,mul_comm (h+1)]
    exact ha
  have hc := sum_mul_sq_le_sq_mul_sq (R := ℝ) univ (fun _ => (1:ℝ)) (fun G => |Y G|)
  simp only [one_mul,one_pow,sq_abs,sum_const,card_univ,nsmul_eq_mul,mul_one,Y,variance] at hc
  apply (pow_le_pow_left₀ (by positivity) hb 2).trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans_eq (by ring)
end Response.Zigzag
