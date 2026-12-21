module

public import Response.SATSign.FaceTailGeometric
@[expose] public section

namespace Response.SATSign
open Finset

theorem rowSeries_summable (p q : ℝ) {v : ℝ} (hv : 0≤v) (hv' : v<1)
    {x : ℕ→ℝ} (hx : Summable (fun i=>|x i|)) :
    Summable (fun i=>|realCoeffStep p q v x i|) := by
  let y := realCoeffStep p q v x
  let ax := fun i=>|x i|
  let ay := fun i=>|y i|
  have hP (n : ℕ) : rowSum n ay ≤ (|p|+|q|)*(∑' i,|x i|)/(1-v) := by
    have hi (j : ℕ) : ay j≤|p| * ax j+|q| * prevRow ax j+v*prevRow ay j := by
      cases j with
      | zero => simp [ax,ay,y,realCoeffStep,prevRow,abs_mul]
      | succ j =>
        simp only [ax,ay,y,realCoeffStep,prevRow]
        refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
        simp only [abs_mul,abs_of_nonneg hv]
        exact le_rfl
    have H := sum_le_sum (s:=range n) (fun j _=>hi j)
    simp only [sum_add_distrib,← mul_sum] at H
    change rowSum n ay ≤ |p| * rowSum n ax+|q| * rowSum n (prevRow ax)+v*rowSum n (prevRow ay) at H
    have ha := mul_le_mul_of_nonneg_left (rowSum_prev (x:=ax) (N:=n) (fun j _=>abs_nonneg _)) (abs_nonneg q)
    have hb := mul_le_mul_of_nonneg_left (rowSum_prev (x:=ay) (N:=n) (fun j _=>abs_nonneg _)) hv
    have hc : rowSum n ax≤∑' i,|x i| := hx.sum_le_tsum (range n) (fun _ _=>abs_nonneg _)
    have hcc := mul_le_mul_of_nonneg_left hc (show 0≤|p|+|q| by positivity)
    apply (le_div_iff₀ (sub_pos.2 hv')).2
    nlinarith only [H,ha,hb,hcc]
  exact summable_of_sum_range_le (fun _=>abs_nonneg _) hP

noncomputable def rowEval (z : ℝ) (x : ℕ→ℝ) : ℝ := ∑' j,x j*z^j

theorem rowEval_summable {z : ℝ} (hz : 0≤z) (hz' : z≤1) {x : ℕ→ℝ}
    (hx : Summable (fun i=>|x i|)) : Summable (fun j=>x j*z^j) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hx
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hz hz')

theorem rowEval_prev {z : ℝ} (hz : 0≤z) (hz' : z≤1) {x : ℕ→ℝ}
    (hx : Summable (fun i=>|x i|)) :
    Summable (fun j=>prevRow x j*z^j) ∧ rowEval z (prevRow x)=z*rowEval z x := by
  have hs := (rowEval_summable hz hz' hx).mul_right z
  have he (j : ℕ) : prevRow x (j+1)*z^(j+1)=(x j*z^j)*z := by
    rw [prevRow,pow_succ,mul_assoc]
  have hss : Summable (fun j=>prevRow x j*z^j) :=
    (summable_nat_add_iff 1).mp (hs.congr (fun j=> (he j).symm))
  refine ⟨hss,?_⟩
  have hh := hss.sum_add_tsum_nat_add 1
  simp only [sum_range_one,prevRow,zero_mul,zero_add] at hh
  change (∑' j : ℕ,x j*z^(j+1))=(∑' j : ℕ,prevRow x j*z^j) at hh
  unfold rowEval
  rw [← hh]
  simp_rw [pow_succ,← mul_assoc]
  rw [tsum_mul_right,mul_comm]

theorem rowEval_solve {p q v z : ℝ} (hv : 0≤v) (hv' : v<1) (hz : 0≤z) (hz' : z≤1)
    {x : ℕ→ℝ} (hx : Summable (fun j=>|x j|)) :
    rowEval z (realCoeffStep p q v x)=((p+q*z)/(1-v*z))*rowEval z x := by
  let y := realCoeffStep p q v x
  have hy : Summable (fun j=>|y j|) := rowSeries_summable p q hv hv' hx
  have hq := rowEval_prev hz hz' hx
  have hvv := rowEval_prev hz hz' hy
  have h (j : ℕ) :
      y j*z^j=p*(x j*z^j)+q*(prevRow x j*z^j)+v*(prevRow y j*z^j) := by
    cases j <;> simp only [y,realCoeffStep,prevRow,zero_mul,mul_zero,add_zero] <;> ring
  have H : rowEval z y = p*rowEval z x+q*rowEval z (prevRow x)+v*rowEval z (prevRow y) := by
    unfold rowEval
    simp_rw [h]
    rw [Summable.tsum_add, Summable.tsum_add,tsum_mul_left,tsum_mul_left,tsum_mul_left]
    · exact (rowEval_summable hz hz' hx).mul_left _
    · exact hq.1.mul_left _
    · exact ((rowEval_summable hz hz' hx).mul_left _).add (hq.1.mul_left _)
    · exact hvv.1.mul_left _
  rw [hq.2,hvv.2] at H
  have hD : 0<1-v*z := sub_pos.2 ((mul_le_of_le_one_right hv hz').trans_lt hv')
  change rowEval z y=((p+q*z)/(1-v*z))*rowEval z x
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hD.ne').2
  linear_combination H

theorem rowEval_layers {p q v z : ℝ} (hv : 0≤v) (hv' : v<1) (hz : 0≤z) (hz' : z≤1)
    {x : ℕ→ℝ} (hx : Summable (fun j=>|x j|)) (k : ℕ) :
    Summable (fun j=>|realCoeffLayers p q v x k j|) ∧
    rowEval z (realCoeffLayers p q v x k)=(((p+q*z)/(1-v*z))^k)*rowEval z x := by
  induction k with
  | zero => simpa [realCoeffLayers] using hx
  | succ k ih =>
    refine ⟨rowSeries_summable _ _ hv hv' ih.1,?_⟩
    rw [realCoeffLayers,rowEval_solve hv hv' hz hz' ih.1,ih.2,pow_succ]
    ring

end Response.SATSign
