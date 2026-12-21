module

public import ERMixLowGamma
@[expose] public section

/-! The aggregate linear term pays only the complement, including
the wildcard. For the quadratic term, an entrywise change of
O(1/k) suffices, avoiding the matrix comparison. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Low
variable (h : Scale k d) (B : Finset (Fin k))

include h

theorem gamma_mass (z : G.D × G.X) :
    (∑ a ∈ B, ∑ b ∈ B, shift G a z * shift G b z) ≤
      4 * ((1-∑ a ∈ B, P G a z) + (1-(B.card:ℝ)*p G z)) := by
  let x := ∑ a ∈ B, P G a z
  let y := (B.card:ℝ)*p G z
  have hn : 0 ≤ x := sum_nonneg fun a _ => (P_unit G a z).1
  have hx : x ≤ 1 := (sum_le_sum_of_subset_of_nonneg (f:=fun a => P G a z)
    (subset_univ B) (fun a _ _ => (P_unit G a z).1)).trans (G.post z.2).sub
  have yn : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) (p_unit G z).1
  have hy : y ≤ 1 := (mul_le_mul_of_nonneg_left (p_unit G z).2
    (Nat.cast_nonneg B.card)).trans (by rw [mul_one_div]; exact frac_le h B)
  have u : (x-y)^2 ≤ (1-x)+(1-y) := by
    nlinarith only [mul_nonneg hn (sub_nonneg.mpr hx),mul_nonneg yn (sub_nonneg.mpr hy),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hp : 1/4 ≤ (1-p G z)^2 := by nlinarith [small_p G h z]
  simp only [← mul_sum,← sum_mul,← sq,shift,← sum_div,sum_sub_distrib,
    sum_const,nsmul_eq_mul,div_pow]
  rw [div_le_iff₀ (show 0 < (1-p G z)^2 by linarith)]
  change (x-y)^2 ≤ 4 * ((1-x)+(1-y)) * (1-p G z)^2
  nlinarith only [u,mul_le_mul_of_nonneg_left hp ((sq_nonneg _).trans u)]

theorem gamma_sum (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) :
    ∑ a ∈ B, ∑ b ∈ B, gamma G a b ≤ 16*(k:ℝ)*(1-frac B+1/k) := by
  simp only [gamma,← mul_sum]
  have bound := Probe.mono G.joint (gamma_mass G h B)
  simp only [Probe.scale,Probe.add,avg_sub,avg_const,avg_sum,avg_P,sum_const,nsmul_eq_mul] at bound
  refine (mul_le_mul_of_nonneg_left bound h.kp.le).trans ?_
  have kp := h.kp
  have uk : 1/((k:ℝ)-1) ≤ 2/k := by
    rw [div_le_div_iff₀ (by linarith [h.huge]) kp]
    linarith [h.huge]
  have ee : (B.card:ℝ) * avg G.joint (p G) = frac B * r G := by
    unfold frac r
    field_simp
  rw [ee,r_eq G h.hk]
  have b : frac B * avg G.u G.bare ≤ 2/k :=
    (mul_le_mul_of_nonneg_left (hw.trans uk) (frac_nn B)).trans
      (mul_le_of_le_one_left (by positivity) (frac_le h B))
  rw [mul_comm 16,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ kp.le
  rw [div_eq_mul_one_div] at b
  linarith only [frac_le h B,b]

theorem gamma_cov (a b : Fin k) :
    |gamma G a b - cov G a b| ≤ 16/(k:ℝ) := by
  have kp := h.kp
  let w (z : G.D × G.X) := P G a z + p G z
  have bnd (z) : |shift G a z * shift G b z -
      (P G a z - p G z) * (P G b z - p G z)| ≤ 8/(k:ℝ) * w z := by
    let v := p G z
    have nv : 0 ≤ v := (p_unit G z).1
    have pv : v ≤ 1/2 := small_p G h z
    have gt : 0 < 1-v := by linarith
    have u : |((1-v)^2)⁻¹ - 1| ≤ 8/(k:ℝ) := by
      have gt2 : 0 < (1-v)^2 := by positivity
      rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ gt2).mpr (by nlinarith)))]
      refine le_trans (b:=8*v) ?_ (by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (p_unit G z).2 (by norm_num))
      rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ gt2]
      have hq : 1/4 ≤ (1-v)^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hq nv]
    have ax : |P G a z - v| ≤ w z := by
      unfold w
      change _ ≤ P G a z + v
      exact abs_le.mpr ⟨by linarith [(P_unit G a z).1],by linarith⟩
    have bx : |P G b z - v| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(P_unit G b z).1],by linarith [(P_unit G b z).2]⟩
    have qq : |(P G a z - v) * (P G b z - v)| ≤ w z := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) bx).trans ax
    unfold shift
    rw [div_mul_div_comm,← sq,div_eq_mul_inv,← mul_sub_one,abs_mul,mul_comm]
    exact mul_le_mul u qq (abs_nonneg _) (by positivity)
  rw [gamma,cov,← mul_sub,← avg_sub,abs_mul,abs_of_pos kp]
  refine (mul_le_mul_of_nonneg_left (Reverse.avg_abs G.joint bnd) kp.le).trans ?_
  simp only [w,Probe.scale,Probe.add,avg_P]
  have q := (r_unit G h.hk).2
  unfold r at q
  field_simp
  linarith

#print axioms gamma_cov
#print axioms gamma_sum

end Low
end Response.ERLower.Mixed
