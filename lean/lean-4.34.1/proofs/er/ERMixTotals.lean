module

public import ERMixGroups
@[expose] public section

/-! Aggregate the colour estimates in the normalization of the
compact chart. All group sums still divide by the entire alphabet. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)
open Low (frac frac_nn)

def part (S : Finset (Fin k)) (f : Fin k → ℝ) := (∑ a ∈ S, f a)/(k:ℝ)

theorem part_le (S : Finset (Fin k)) {f g : Fin k → ℝ} {e : ℝ}
    (h : ∀ a ∈ S, f a ≤ g a + e) : part S f ≤ part S g + frac S * e := by
  have hh := div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg k)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  exact hh.trans_eq (by unfold part frac; ring)

variable {G} (R : Groups G)
namespace Groups
include w
theorem star_le (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) :
    E G d (fun s => entropyMass (T w.hk G s)) ≤
      E G d (fun s => entropyMass (TG w.hk G R.B s)) + mixErr k (frac R.B) (frac R.H) +
        part R.I (innerCost G w.hk d) + part R.H (highCost G w.hk d) := by
  apply (combine G w R.H R.B R.I hw R.high R.dis R.rest).trans_eq
  simp only [part,innerCost,highCost,mixErr,frac,sum_add_distrib,sum_const,nsmul_eq_mul,
    mul_one,←mul_sum]
  have kp := w.kp
  field_simp
  ring

theorem direct_edge :
    part R.H (direct G d) + part R.I (direct G d) +
    (rate k d / k) * (∑ a ∈ R.B, ∑ b ∈ R.B, cov G a b ^ 2) / 2 -
    (rate k d / k) * (frac R.H + frac R.I + 1/k) ≤ d/2 * edgeCost G := by
  have h := mul_le_mul_of_nonneg_left (centered_bill G w.hk R.B)
    (div_nonneg (rate_pos w).le w.kp.le)
  rw [←R.outside] at h
  have c := R.outside (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at c
  rw [←c] at h
  have kp := w.kp
  simp only [part,direct,frac,←mul_sum]
  unfold rate at h ⊢
  convert h using 1 <;> field_simp

theorem fee_edge :
    part R.B (fee G d) + part R.H (fee G d) + part R.I (fee G d) ≤ d/2 * edgeCost G := by
  rw [part,part,part,←add_div,←add_div,R.total]
  have h := mul_le_mul_of_nonneg_left (complement_bill G w.hk)
    (div_nonneg (rate_pos w).le w.kp.le)
  have kp := w.kp
  simp only [fee,baseline,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,←mul_sum,←sum_mul] at h ⊢
  unfold rate at h ⊢
  have km : 0 < (k:ℝ)-1 := by linarith [w.huge]
  field_simp at h ⊢
  linarith only [h]

#print axioms direct_edge
#print axioms fee_edge
end Groups
end Response.ERLower.Mixed
