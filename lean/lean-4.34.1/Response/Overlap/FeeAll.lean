module

public import Response.Overlap.Fee
public import Response.Overlap.Row
public import Response.Overlap.RowBound
@[expose] public section
open Real Finset
open scoped Classical
noncomputable section
namespace Response.Overlap.Shift

structure Safe (T k d v : ℝ) : Prop where
  size : 1000 ≤ k
  range : k ≤ exp T
  large : 1 ≤ T
  strength : 8*T^2 ≤ d
  close : rate T d ≤ v
  price : rate T d ≤ 0.00005
  floor : 2*k*exp (-T) ≤ 0.005/(k-1)

variable {I : Type} [Fintype I] {x : I → ℝ} {k T d v : ℝ}
theorem Safe.all (s : Safe T k d v) (h : Row k x) :
    ∑ i, (1/k)*fee T d (x i/(1/k)) ≤ v*rel k x := by
  have hp : 0 < k := by linarith [s.size]
  unfold rel
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have he : x i ≤ 1 := (single_le_sum (f := x) (fun j _ => h.nn j) (mem_univ i)).trans h.total.le
  have hn : 0 ≤ x i / (1/k) := div_nonneg (h.nn i) (by positivity)
  have ht : x i / (1/k) ≤ exp T := by
    rw [one_div,div_inv_eq_mul]
    exact (mul_le_of_le_one_left hp.le he).trans s.range
  have hi := fee_cost s.large s.strength hn ht
  apply (mul_le_mul_of_nonneg_left hi (one_div_pos.mpr hp).le).trans
  rw [mul_left_comm]
  have hh : (1/k)*divCost (x i/(1/k)) 1 = divCost (x i) (1/k) := by
    unfold divCost; rw [div_one]; field_simp
  rw [hh]
  exact mul_le_mul_of_nonneg_right s.close (by simpa using test (h.nn i) (one_div_pos.mpr hp) 0)
theorem Safe.one (s : Safe T k d v) (h : Row k x) (j : I) :
    ∑ i, 1*fee T d (x i/1) ≤ 0.0001*(1-x j) + 0.005/(k-1) := by
  have he (i) : x i ≤ 1 := (single_le_sum (f := x) (fun a _ => h.nn a) (mem_univ i)).trans h.total.le
  have he' (i) : x i ≤ exp T := (he i).trans ((show 1 ≤ k by linarith [s.size]).trans s.range)
  have hp : 0 < k-1 := by linarith [s.size]
  have hd : 0 < d := by nlinarith [s.strength,s.large]
  have h1 : fee T d (x j) ≤ 0.00005*(1-x j) := by
    apply (fee_cost s.large s.strength (h.nn j) (he' j)).trans
    have ht : divCost (x j) 1 ≤ 1-x j := by
      unfold divCost
      rw [div_one]
      linarith [mul_nonpos_of_nonneg_of_nonpos (h.nn j) (log_nonpos (h.nn j) (he j))]
    exact mul_le_mul s.price ht (by simpa using test (h.nn j) zero_lt_one 0) (by norm_num)
  have hb : 4*T^2/d ≤ 0.00005 := by
    have hh := s.price
    unfold rate at hh
    rw [show 64*T^2/d = 16*(4*T^2/d) by ring] at hh
    linarith [exp_pos (-T)]
  have hs (i) : fee T d (x i) ≤ 0.00005*x i + 2*exp (-T) := by
    apply (fee_bound s.large s.strength (h.nn i) (he' i)).trans
    linarith [mul_le_mul_of_nonneg_right hb (add_nonneg (h.nn i) (exp_pos (-T)).le),
      exp_pos (-T)]
  have hh := sum_le_sum (s := univ.erase j) (fun i _ => hs i)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hh
  have hj : ∑ i ∈ univ.erase j, x i = 1-x j := by
    linarith [add_sum_erase univ x (mem_univ j),h.total]
  rw [hj] at hh
  have hc : ((univ.erase j).card:ℝ) ≤ k := by
    rw [h.card]; exact_mod_cast card_le_univ (univ.erase j)
  simp only [one_mul,div_one]
  rw [← add_sum_erase _ _ (mem_univ j)]
  linarith [mul_le_mul_of_nonneg_right hc (exp_pos (-T)).le,s.floor]
end Response.Overlap.Shift
