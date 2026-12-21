module

public import ERMixLowExp
public import ERMixLowSquare
@[expose] public section

/-! Only two colours at a time are needed. In the complement each
row has one diagonal entry, and all remaining overlaps are at most
one half. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Low
variable (h : Scale k d) (B : Finset (Fin k))

variable (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1))
  (hB : ∀ a ∈ B, t G a a ≤ 0.000001)

include h hw

include hB in
theorem miss_low :
    E G d (fun s => miss G B s ^ 2) ≤ frac B ^ 2 * W k / (k:ℝ)^2 := by
  unfold miss
  rw [E_sq_sum G h B (ok_A G)]
  have bd := sum_le_sum (s:=B) fun a ha => sum_le_sum (s:=B) fun b hb =>
    miss_rate G h hw a b 4 (by norm_num; linarith [small_t G (hB a ha) (hB b hb)])
  refine bd.trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,frac]
  ring

theorem miss_any :
    E G d (fun s => miss G B s ^ 2) ≤ 2*(B.card:ℝ)*W k/(k:ℝ)^2 := by
  unfold miss
  rw [E_sq_sum G h B (ok_A G)]
  have row (a : Fin k) (ha : a ∈ B) :
      ∑ b ∈ B, E G d (fun s => A G a s * A G b s) ≤ 2*W k/(k:ℝ)^2 := by
    rw [← add_sum_erase _ _ ha]
    have de := miss_rate G h hw a a 2 (by norm_num; linarith [(t_unit G h.hk a a).2])
    have off := sum_le_sum (s:=B.erase a) fun b hb => miss_rate G h hw a b 3
      (by norm_num; linarith [t_half G h.hk a b (mem_erase.mp hb).1.symm])
    refine (add_le_add de off).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have ne : ((B.erase a).card:ℝ) ≤ k := by
      exact_mod_cast (B.erase a).card_le_univ.trans_eq (Fintype.card_fin k)
    have kp := h.kp
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right ne
      (div_nonneg W_pos.le (by positivity)))).trans_eq (by field_simp; ring)
  refine (sum_le_sum row).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

include hB in
theorem miss_all :
    E G d (fun s => miss G univ s ^ 2) ≤
      4*(1-frac B+1/k)*W k/k := by
  have m (s) : miss G univ s = miss G B s + miss G Bᶜ s :=
    (sum_add_sum_compl B (fun a => A G a s)).symm
  have bd := E_mono h.pos.le (ok_miss G univ).sq
    (((ok_miss G B).sq.scale 2).add ((ok_miss G Bᶜ).sq.scale 2))
    fun s => by rw [m]; nlinarith only [sq_nonneg (miss G B s - miss G Bᶜ s)]
  rw [E_add h.pos.le ((ok_miss G B).sq.scale 2) ((ok_miss G Bᶜ).sq.scale 2),
    E_scale,E_scale] at bd
  refine bd.trans ((add_le_add (mul_le_mul_of_nonneg_left (miss_low G h B hw hB)
    (by norm_num : (0:ℝ) ≤ 2)) (mul_le_mul_of_nonneg_left (miss_any G h Bᶜ hw)
    (by norm_num : (0:ℝ) ≤ 2))).trans ?_)
  rw [frac_compl h B]
  have kp := h.kp
  have w := W_pos (k:=k)
  field_simp
  nlinarith only [(show frac B^2 ≤ 1 from pow_le_one₀ (frac_nn B) (frac_le h B)),w,
    mul_le_mul_of_nonneg_right ((show frac B^2 ≤ 1 from pow_le_one₀ (frac_nn B) (frac_le h B))) w.le]

#print axioms miss_all

end Low
end Response.ERLower.Mixed
