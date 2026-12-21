module

public import ERMixCrossRate
public import ERMixLowBlock
@[expose] public section

/-! Pay the whole low block in one comparison. The tangent for the
square root is chosen after the block size is fixed. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Cross
variable (h : Scale k d)

def radius (B : Finset (Fin k)) := √(((B.card:ℝ)/k)/k)

theorem radius_nn (B : Finset (Fin k)) : 0 ≤ radius B := sqrt_nonneg _

theorem radius_sq (B : Finset (Fin k)) :
    radius B ^ 2 = ((B.card:ℝ)/k)/k := Real.sq_sqrt (by positivity)

include h

theorem sqrt_le (a : Fin k) (s : Sample G) {x y : ℝ} (hn : 0 ≤ x)
    (hy : x ≤ y / Z₀ h.hk G s) :
    √(Ta h.hk G a s * x) ≤ √(A G a s) * √y / Z₀ h.hk G s := by
  have hz := Z₀_pos h.hk G s
  have e := div_le_div_of_nonneg_right (X_le G a s) hz.le
  refine (Real.sqrt_le_sqrt (mul_le_mul e hy hn (div_nonneg (A_unit G a s).1 hz.le))).trans_eq ?_
  rw [div_mul_div_comm,Real.sqrt_div (mul_nonneg (A_unit G a s).1
    (by simpa only [zero_mul] using (le_div_iff₀ hz).mp (hn.trans hy))),Real.sqrt_mul (A_unit G a s).1,
    Real.sqrt_mul_self hz.le]

theorem group_point (a : Fin k) (B : Finset (Fin k)) (s : Sample G) :
    (2 * radius B) * √(Ta h.hk G a s * TG h.hk G B s) ≤
      radius B ^ 2 * (√(A G a s) / Z₀ h.hk G s) +
        ∑ b ∈ B, √(A G a s) * A G b s / Z₀ h.hk G s := by
  have hz := Z₀_pos h.hk G s
  have m : TG h.hk G B s ≤ Low.miss G B s / Z₀ h.hk G s := by
    unfold TG Ta Low.miss
    rw [sum_div]
    exact sum_le_sum fun b _ => div_le_div_of_nonneg_right (X_le G b s) hz.le
  refine (mul_le_mul_of_nonneg_left (sqrt_le G h a s (TG_nonneg h.hk G B s) m)
    (mul_nonneg (by norm_num) (radius_nn B))).trans ?_
  rw [← sum_div,← mul_sum]
  have b : 2 * radius B * √(Low.miss G B s) ≤ radius B ^ 2 + Low.miss G B s := by
    nlinarith only [sq_nonneg (radius B - √(Low.miss G B s)),Real.sq_sqrt (Low.miss_nn G B s)]
  have e := mul_le_mul_of_nonneg_left b (div_nonneg (sqrt_nonneg (A G a s)) hz.le)
  unfold Low.miss at *
  simp only [div_eq_mul_inv] at e ⊢
  linarith only [e]

variable (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1))
include hw

theorem pair (a b : Fin k) (hab : a ≠ b) :
    E G d (fun s => √(Ta h.hk G a s * Ta h.hk G b s)) ≤
      6 * K G a * K G b / (k:ℝ)^3 := by
  refine le_trans ?_ (pair_rate G h hw a b hab)
  simp only [div_eq_mul_inv]
  exact E_mono h.pos.le ((ok_Ta h.hk G a).mul (ok_Ta h.hk G b)).sqrt
    (((ok_A G a).sqrt.mul (ok_A G b).sqrt).mul (ok_Z₀_inv h.hk G))
    fun s => by
      rw [← div_eq_mul_inv]
      exact sqrt_le G h a s (Ta_nonneg h.hk G b s)
        (div_le_div_of_nonneg_right (X_le G b s) (Z₀_pos h.hk G s).le)

theorem group (a : Fin k) (B : Finset (Fin k)) (ha : a ∉ B) :
    E G d (fun s => √(Ta h.hk G a s * TG h.hk G B s)) ≤
      6 * K G a * radius B / k := by
  by_cases hb : B = ∅
  · subst B
    simp [TG,radius,E_const G h.pos.le]
  have kp := h.kp
  have cp : 0 < (B.card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr (ne_empty_iff_nonempty.mp hb))
  have rp : 0 < radius B := by unfold radius; positivity
  let f s := √(A G a s) / Z₀ h.hk G s
  let g (b) s := √(A G a s) * A G b s / Z₀ h.hk G s
  have fo : OK G f := by
    simp only [f,div_eq_mul_inv]
    exact (ok_A G a).sqrt.mul (ok_Z₀_inv h.hk G)
  have go (b) (_ : b ∈ B) : OK G (g b) := by
    simp only [g,div_eq_mul_inv]
    exact ((ok_A G a).sqrt.mul (ok_A G b)).mul (ok_Z₀_inv h.hk G)
  have bd := E_mono h.pos.le
    (((ok_Ta h.hk G a).mul (ok_TG h.hk G B)).sqrt.scale (2 * radius B))
    ((fo.scale (radius B ^ 2)).add (OK.sum B go)) (group_point G h a B)
  rw [E_add h.pos.le (fo.scale _) (OK.sum B go),E_scale,E_scale,E_sum h.pos.le B go] at bd
  apply le_of_mul_le_mul_left _ (show 0 < 2*radius B by positivity)
  refine bd.trans ((add_le_add (mul_le_mul_of_nonneg_left (root_rate G h hw a) (sq_nonneg _))
    (sum_le_sum (s:=B) fun b h' => mixed_rate G h hw a b (by rintro rfl; contradiction))).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,show 2*radius B*(6*K G a*radius B/k)=
    12*K G a*radius B^2/k by ring,radius_sq]
  ring

#print axioms group

end Cross
end Response.ERLower.Mixed
