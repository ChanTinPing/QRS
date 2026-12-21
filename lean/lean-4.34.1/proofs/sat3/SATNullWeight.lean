module

public import SATNullHarmonic
@[expose] public section

/-! The null-end quadratic penalty and its outward rounded weights. -/

noncomputable section
namespace Response.SATSign

private theorem square_div_chord {u p q x y : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hp : 0 < p) (hq : 0 < q) :
    (u*x+(1-u)*y)^2/(u*p+(1-u)*q) ≤ u*(x^2/p)+(1-u)*(y^2/q) := by
  have hU : 0 ≤ 1-u := sub_nonneg.mpr hu'
  have hN : 0 < u*p+(1-u)*q := by
    rcases hu.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_add, sub_zero, one_mul]
      exact hq
    · exact add_pos_of_pos_of_nonneg (mul_pos h hp) (mul_nonneg hU hq.le)
  have he : u*(x^2/p)+(1-u)*(y^2/q)-(u*x+(1-u)*y)^2/(u*p+(1-u)*q) =
      (u*(1-u)*(q*x-p*y)^2)/(p*q*(u*p+(1-u)*q)) := by
    field_simp [hp.ne', hq.ne', hN.ne']
    ring
  exact sub_nonneg.mp (he.symm ▸ div_nonneg (mul_nonneg (mul_nonneg hu hU) (sq_nonneg _)) (by positivity))

def nullPenaltyWeight (m n : ℝ) : ℝ :=
  0.145981*(m+n)^2/((4/3-2*0.356127)*m+(2/3-2*0.356127)*n)

private def nullWeightDen (m n : ℝ) : ℝ := (4/3-2*0.356127)*m+(2/3-2*0.356127)*n

private theorem nullWeightDen_pos {m n : ℝ} (hm : 0 < m) (hn : n ≤ m) :
    0 < nullWeightDen m n := by
  unfold nullWeightDen
  nlinarith only [hm, hn]

private theorem nullWeight_mono_second {m n n' : ℝ} (hm : 0 < m) (hn : 0 ≤ n)
    (h : n ≤ n') (h' : n' ≤ m) : nullPenaltyWeight m n ≤ nullPenaltyWeight m n' := by
  change (0.145981:ℝ)*(m+n)^2/nullWeightDen m n ≤
    (0.145981:ℝ)*(m+n')^2/nullWeightDen m n'
  apply div_le_div₀ (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hm.le hn) (add_le_add_right h _) 2) (by norm_num))
    (nullWeightDen_pos hm h')
  unfold nullWeightDen
  nlinarith only [h]

private theorem nullWeight_diagonal {m : ℝ} (hm : 0 < m) :
    nullPenaltyWeight m m = (4*0.145981/(2-4*0.356127))*m := by
  unfold nullPenaltyWeight
  field_simp [hm.ne']
  ring

/-- Enclose the null-row penalty from upper moment and prior bounds. If
the true moment falls below the prior cap, use the diagonal endpoint. -/
theorem nullWeight_endpoints {m n M N : ℝ} (hm : 0 < m) (hn : 0 ≤ n) (hnm : n ≤ m)
    (hnN : n ≤ N) (hmM : m ≤ M) (hN : 0 < N) (hNM : N ≤ M) :
    nullPenaltyWeight m n ≤ max (nullPenaltyWeight N N) (nullPenaltyWeight M N) := by
  rcases le_total m N with h | h
  · refine (nullWeight_mono_second hm hn hnm le_rfl).trans ?_
    rw [nullWeight_diagonal hm]
    apply le_max_of_le_left
    rw [nullWeight_diagonal hN]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  refine (nullWeight_mono_second hm hn hnN h).trans ?_
  rcases hNM.eq_or_lt with hEq | hlt
  · have he : m=N := le_antisymm (hmM.trans_eq hEq.symm) h
    rw [he]
    exact le_max_left _ _
  let u := (m-N)/(M-N)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr h) (sub_pos.mpr hlt).le
  have hu' : u ≤ 1 := (div_le_one (sub_pos.mpr hlt)).2 (sub_le_sub_right hmM N)
  have he : u*(M+N)+(1-u)*(N+N) = m+N := by
    unfold u
    field_simp [(sub_pos.mpr hlt).ne']
    ring
  have hd : u*nullWeightDen M N+(1-u)*nullWeightDen N N = nullWeightDen m N := by
    unfold u nullWeightDen
    field_simp [(sub_pos.mpr hlt).ne']
    ring
  have hC := square_div_chord (x:=M+N) (y:=N+N) hu hu'
    (nullWeightDen_pos (hN.trans hlt) hNM) (nullWeightDen_pos hN le_rfl)
  rw [he, hd] at hC
  have hr := mul_le_mul_of_nonneg_left hC (show (0:ℝ) ≤ 0.145981 by norm_num)
  have hweighted : nullPenaltyWeight m N ≤ u*nullPenaltyWeight M N+(1-u)*nullPenaltyWeight N N := by
    unfold nullPenaltyWeight
    unfold nullWeightDen at hr
    simp only [div_eq_mul_inv] at hr ⊢
    convert hr using 1 <;> ring
  have hmax := add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right (nullPenaltyWeight N N) (nullPenaltyWeight M N)) hu)
    (mul_le_mul_of_nonneg_left (le_max_left (nullPenaltyWeight N N) (nullPenaltyWeight M N)) (sub_nonneg.mpr hu'))
  exact hweighted.trans (hmax.trans_eq (by ring))

theorem nullWeight_pos {m n : ℝ} (hm : 0 < m) (hn : 0 ≤ n) (hnm : n ≤ m) :
    0 < nullPenaltyWeight m n :=
  div_pos (mul_pos (by norm_num) (sq_pos_of_pos (add_pos_of_pos_of_nonneg hm hn))) (nullWeightDen_pos hm hnm)

theorem nullWeight_tail_point {m n : ℝ} (hm : 0 < m) (hn : 0 ≤ n) (hnm : n ≤ m) :
    nullPenaltyWeight m n ≤ 0.236*m+0.79*n := by
  apply (div_le_iff₀ (nullWeightDen_pos hm hnm)).mpr
  unfold nullWeightDen
  nlinarith only [sq_nonneg m, sq_nonneg n, mul_nonneg (sub_nonneg.mpr hnm) hn]

def nullWeightUnits (m n : ℤ) : ℤ :=
  ceilDiv (437943*(m+n)^2) (2000000*(n+2*m)-2136762*(m+n))

/-- Literal upward integer rounding for the diagonal weights used in a
finite harmonic row. The displayed denominator is positive on the required box. -/
theorem nullWeightUnits_sound {m n : ℤ} (hm : 0 < m) (hmn : n ≤ m) :
    nullPenaltyWeight ((m:ℝ)/10^10) ((n:ℝ)/10^10) ≤ (nullWeightUnits m n : ℝ)/10^10 := by
  let D : ℤ := 2000000*(n+2*m)-2136762*(m+n)
  have hD : 0 < D := by unfold D; omega
  have hDr : 0 < (D:ℝ) := by exact_mod_cast hD
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 10^10)).mpr
  unfold nullWeightUnits
  refine le_trans ?_ (div_le_ceil _ hD)
  have hd : nullWeightDen ((m:ℝ)/10^10) ((n:ℝ)/10^10) = (D:ℝ)/(3000000*10^10) := by
    unfold D nullWeightDen
    push_cast
    ring
  change (0.145981:ℝ)*((m:ℝ)/10^10+(n:ℝ)/10^10)^2/
    nullWeightDen ((m:ℝ)/10^10) ((n:ℝ)/10^10)*10^10 ≤ ((437943*(m+n)^2:ℤ):ℝ)/(D:ℝ)
  rw [hd]
  push_cast
  apply le_of_eq
  field_simp [hDr.ne']
  ring

end Response.SATSign
