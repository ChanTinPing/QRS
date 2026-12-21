module

public import ERMixCrossBudget
@[expose] public section

/-! Total pairwise geometric means for mixing the high colours with
one another and with the entire low block. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real

variable (h : Scale k d) (H B : Finset (Fin k)) (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1))

namespace Cross

include h hw

theorem high_pairs :
    ∑ a ∈ H, ∑ b ∈ H.erase a, E G d (fun s => √(Ta h.hk G a s * Ta h.hk G b s)) ≤
      (6 / (k:ℝ)^2) * ∑ a ∈ H, K G a ^ 2 := by
  have kp := h.kp
  have upper (a) : ∑ b ∈ H.erase a, E G d (fun s => √(Ta h.hk G a s * Ta h.hk G b s)) ≤
      (6 / (k:ℝ)^3) * K G a * (∑ b ∈ H, K G b) := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset a H)
      (fun b _ _ => mul_nonneg (mul_nonneg (by positivity) (K_pos G a).le) (K_pos G b).le))
    exact sum_le_sum fun b hb =>
      (pair G h hw a b (mem_erase.mp hb).1.symm).trans_eq (by ring)
  refine (sum_le_sum (s:=H) fun a _ => upper a).trans ?_
  rw [← sum_mul,← mul_sum,mul_assoc,← sq]
  have e : (∑ a ∈ H, K G a)^2 ≤ (H.card:ℝ) * ∑ a ∈ H, K G a ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℝ)) (K G)
  have card : (H.card:ℝ) ≤ k := by exact_mod_cast H.card_le_univ.trans_eq (Fintype.card_fin k)
  have q := e.trans (mul_le_mul_of_nonneg_right card (sum_nonneg fun _ _ => sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 6 / (k:ℝ)^3)).trans_eq (by field_simp)

theorem high_group (dis : Disjoint H B) :
    ∑ a ∈ H, E G d (fun s => √(Ta h.hk G a s * TG h.hk G B s)) ≤
      (6*radius B/k) * ∑ a ∈ H, K G a ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  refine (group G h hw a B (disjoint_left.mp dis ha)).trans ?_
  have e := K_one G h a
  have f : K G a ≤ K G a ^ 2 := by nlinarith
  have r := radius_nn B
  exact le_trans (le_of_eq (by ring : 6 * K G a * radius B / k =
    6*radius B/k * K G a)) (mul_le_mul_of_nonneg_left f (by positivity))

end Cross

include h hw in
theorem cross_sqrt (hH : ∀ a ∈ H, 1-0.000001 ≤ t G a a) (dis : Disjoint H B) :
    ∑ a ∈ H, ((∑ b ∈ H.erase a, E G d (fun s => √(Ta h.hk G a s * Ta h.hk G b s))) +
      E G d (fun s => √(Ta h.hk G a s * TG h.hk G B s))) ≤
    10^14 * ((H.card:ℝ)/k) * (1/k + √(((B.card:ℝ)/k)/k)) +
      (1/k)*(∑ a ∈ H, (r G - t G a a)^2) := by
  rw [sum_add_distrib]
  refine (add_le_add (Cross.high_pairs G h H hw) (Cross.high_group G h H B hw dis)).trans ?_
  have budget := sum_le_sum (s:=H) fun a ha => Cross.row_budget G h B a (hH a ha)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at budget
  have charged := mul_le_mul_of_nonneg_left budget (div_nonneg zero_le_one h.kp.le)
  unfold Cross.loss Cross.radius at charged
  unfold Cross.radius
  simp only [div_eq_mul_inv,← inv_pow] at charged ⊢
  linarith only [charged]

#print axioms cross_sqrt
end Response.ERLower.Mixed
