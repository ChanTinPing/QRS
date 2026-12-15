import SATDotNorthMinusPack

/-! Actual skew factors and total geometric price. These three
checks are independent of the 427 interior moment digits. -/
namespace Response.SATSign.Middle.NorthFinite.Arms
set_option exponentiation.threshold 1024
set_option maxRecDepth 12000
open Finset

def ceilCharge (a b : ℕ) := a / b + 1
def capNat (i : Idx) := ceilCharge (wt i * R * den i) (scale^2*(den i - vn i))
def skewNat (n : ℕ) (i : Idx) :=
  ceilCharge (wt i * R * (2 * vn i)^n) (scale^2*(den i + vn i)^n)

def total (g : Idx → ℕ) :=
  (List.ofFn fun i : Fin 62 => (List.ofFn fun j : Fin 62 => g (i,j)).sum).sum

noncomputable section

lemma ceil_dom (x : ℕ) {d : ℕ} (hd : 0 < d) :
    (x:ℝ)/d ≤ ceilCharge x d := by
  simpa only [ceilCharge,Nat.cast_add,Nat.cast_one] using (div_nat x hd).2

lemma total_dom {f : Idx → ℝ} {g : Idx → ℕ} {a b : ℕ} (hb : 0 < b)
    (hc : ∀ i, f i * R ≤ g i) (h : total g * b < a * R) :
    ∑ i, f i < (a:ℝ)/b := by
  have he : total g = ∑ i, g i := by
    rw [Fintype.sum_prod_type]
    simp only [total,List.sum_ofFn]
  rw [he] at h
  have h' : (∑ i, (g i:ℝ)) * b < (a:ℝ)*R := by
    rw [← Nat.cast_sum]
    exact_mod_cast h
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr (by decide)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  apply (lt_div_iff₀ hb').mpr
  apply lt_of_mul_lt_mul_right _ hr.le
  rw [mul_right_comm,sum_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (sum_le_sum (fun i _ => hc i)) hb'.le) h'

lemma cap_dom (i : Idx) : w i / (1-v i) * R ≤ capNat i := by
  have hd : 0 < scale^2*(den i - vn i) :=
    Nat.mul_pos (pow_pos scale_pos _) (Nat.sub_pos_of_lt (vn_lt i))
  have hs : (0:ℝ) < scale := by exact_mod_cast scale_pos
  have hv : (vn i:ℝ) < den i := by exact_mod_cast vn_lt i
  have hd' : (0:ℝ) < den i := by exact_mod_cast den_pos i
  apply le_trans _ (ceil_dom _ hd)
  apply le_of_eq
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (vn_lt i).le]
  unfold w v
  rw [one_sub_div hd'.ne',div_div_eq_mul_div,div_mul_eq_mul_div]
  field_simp

lemma skew_dom (i : Idx) (n : ℕ) : w i * (2*v i/(1+v i))^n * R ≤ skewNat n i := by
  have hd : 0 < scale^2*(den i + vn i)^n :=
    Nat.mul_pos (pow_pos scale_pos _) (pow_pos (Nat.add_pos_left (den_pos i) _) _)
  have hd' : (0:ℝ) < den i := by exact_mod_cast den_pos i
  have hh : 2*v i/(1+v i) = (2*(vn i:ℝ))/(den i + (vn i:ℝ)) := by
    unfold v
    field_simp
  apply le_trans _ (ceil_dom _ hd)
  rw [hh,div_pow]
  unfold w
  push_cast
  rw [div_mul_div_comm,div_mul_eq_mul_div]
  exact le_of_eq (by ring)

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem cap_total : ∑ i, w i / (1-v i) < 4.3 := by
  have hh : total capNat * 10 < 43 * R := by decide +kernel
  convert total_dom (by decide : 0 < 10) cap_dom hh using 1
  norm_num

theorem skew98 : ∑ i, w i * (2*v i/(1+v i))^98 < 0.008634 := by
  have hh : total (skewNat 98) * 1000000 < 8634 * R := by decide +kernel
  convert total_dom (by decide : 0 < 1000000) (fun i => skew_dom i 98) hh using 1
  norm_num

theorem skew28 : ∑ i, w i * (2*v i/(1+v i))^28 < 0.039045 := by
  have hh : total (skewNat 28) * 1000000 < 39045 * R := by decide +kernel
  convert total_dom (by decide : 0 < 1000000) (fun i => skew_dom i 28) hh using 1
  norm_num

theorem V_cap (n : ℕ) : ∑ k ∈ range n, V k ≤ 4.3 := by
  unfold V
  rw [sum_comm]
  apply le_trans _ cap_total.le
  apply sum_le_sum
  intro i _
  rw [← mul_sum,div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (w_nonneg _)
  rw [le_div_iff₀ (sub_pos.mpr (v_mem i).2),geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg (v_mem i).1 _)

theorem V_shape : Minus.Decreasing V := by
  have hp (i : Idx) {s t : ℕ} (h : s ≤ t) : v i^t ≤ v i^s :=
    pow_le_pow_of_le_one (v_mem i).1 (v_mem i).2.le h
  have hgap (n : ℕ) : Minus.gap V n = ∑ i, (w i * (1-v i)) * v i^n := by
    unfold Minus.gap V
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  refine ⟨fun n => sum_nonneg (fun i _ => mul_nonneg (w_nonneg i)
    (pow_nonneg (v_mem i).1 n)),?_,?_⟩
  · intro s t h
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i h) (w_nonneg i)
  · intro s t h
    rw [hgap,hgap]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i h)
      (mul_nonneg (w_nonneg i) (sub_nonneg.mpr (v_mem i).2.le))

#print axioms skew98
#print axioms skew28
#print axioms V_cap
#print axioms V_shape
end
end Response.SATSign.Middle.NorthFinite.Arms
