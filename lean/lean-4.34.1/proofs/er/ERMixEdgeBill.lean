module

public import ERMixEdgePower
public import ERMixCov
@[expose] public section

/-! The two edge estimates. Prices are multiplied by k² before
applying the Poisson prefactor. The low set B is arbitrary. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
variable {k : ℕ} (G : Chart.Grid k) (hk : 2 ≤ k)

theorem second_subset (s : Finset (Fin k)) :
    ∑ a ∈ s, t G a a ^ 2 ≤ ∑ a, ∑ b, t G a b ^ 2 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    fun i _ _ => sq_nonneg _) ?_
  exact sum_le_sum fun a _ => single_le_sum (f := fun b => t G a b ^ 2)
    (fun b _ => sq_nonneg _) (mem_univ a)

include hk in
theorem complement_bill :
    (k:ℝ)^2 * (edgeBase G - edgeCost G) ≤
    (∑ a, (r G ^ 2 - g G a ^ 2)) * (1/(1-1/(k:ℝ))) := by
  have h : ∑ a, g G a ^ 2 ≤ (k:ℝ)^2 * pair G (fun x y => gain (dot G x y)) := by
    have e := pair_tail G univ
    rw [sum_sub_distrib,← sum_div] at e
    linarith only [e,second_subset G univ]
  refine (mul_le_mul_of_nonneg_left (edge_compl G hk) (sq_nonneg (k:ℝ))).trans ?_
  rw [←mul_assoc,mul_sub,pair_dot,sum_sub_distrib]
  exact mul_le_mul_of_nonneg_right (sub_le_sub le_rfl h)
    (div_nonneg zero_le_one (sub_nonneg.mpr (inv_lt hk).le))

include hk in
theorem bare_price :
    (k:ℝ)^2 * pair G (fun x y => gain (bareDot G x y)) ≤
    (k:ℝ)^2 * beta G ^ 2 / 2 + 1/(k:ℝ) := by
  have e : pair G (fun x y => bareDot G x y ^ 2) = beta G ^ 2 := by
    have b (x y) : bareDot G x y ^ 2 = (k:ℝ)^2 * ((p G x * p G x) * (p G y * p G y)) := by
      unfold bareDot; ring
    simp only [pair,b,Probe.scale,avg_right,beta,mul_pow]
    ring
  have h : pair G (fun x y => gain (bareDot G x y)) ≤
      pair G (fun x y => bareDot G x y ^ 2 * (2:ℝ)⁻¹ + (1/(k:ℝ))^3) := by
    apply Probe.mono
    intro x
    apply Probe.mono
    intro y
    have q := bare_unit G hk x y
    have b := (gain_bounds ⟨q.1,q.2.trans (inv_lt hk).le⟩).2.2.trans
      (pow_le_pow_left₀ q.1 q.2 3)
    linarith
  simp only [pair,Probe.add,avg_const,avg_right] at h e
  rw [e] at h
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg (k:ℝ))).trans_eq ?_
  have ke : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp

include hk in
theorem centered_bill (B : Finset (Fin k)) :
    (∑ a ∈ Bᶜ, g G a ^ 2) + (∑ a ∈ B, ∑ b ∈ B, cov G a b ^ 2)/2 -
      (((Bᶜ).card:ℝ)+1)/k ≤ (k:ℝ)^2 * edgeCost G := by
  have h := pair_tail G Bᶜ
  rw [sum_sub_distrib,←sum_div] at h
  have e := mul_le_mul_of_nonneg_left (edge_lower G hk) (sq_nonneg (k:ℝ))
  rw [mul_sub] at e
  have a : (∑ a ∈ B, ∑ b ∈ B, cov G a b ^ 2) + (∑ a ∈ Bᶜ, cov G a a ^ 2) ≤
      ∑ a, ∑ b, cov G a b ^ 2 := by
    rw [←sum_add_sum_compl B]
    exact add_le_add (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
        (subset_univ B) fun j _ _ => sq_nonneg _)
      (sum_le_sum fun i _ => single_le_sum (f := fun b => cov G i b ^ 2)
        (fun b _ => sq_nonneg _) (mem_univ i))
  have b := sum_le_sum (s := Bᶜ) (fun i _ => cov_diag G hk i)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at b
  simp only [div_eq_mul_inv] at h b ⊢
  have c := bare_price G hk
  simp only [div_eq_mul_inv] at c
  linarith only [e,h,a,b,c,cov_price G hk]

#print axioms centered_bill
#print axioms complement_bill
end Response.ERLower.Mixed
