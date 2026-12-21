module

public import SATMidKappa
@[expose] public section

/-! One common-warning cut over the upper middle interval. -/

noncomputable section
namespace Response.SATSign.MidCut
open Finset
open Response.SAT
open SATModel.Boundary (rate rate_pos regular)
local notation "P" => SATModel.Boundary.prior

def weight : ℕ → ℝ
  | 0 => 0.848
  | 1 => 0.227
  | 2 => 0.118
  | _ => 0.072

private def w (j t : ℕ) : ℝ := if j = 0 then 0 else weight t

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem k_floor (j : Fin 3) :
    [505,263,161].getD j.val 0 * Warning3.rowScale ≤
      (10000 : ℤ) * Warning3.kUnits (j.val+1) := by
  fin_cases j <;> decide +kernel

private theorem k_bound {t : ℕ} (ht : t ∈ range 3) :
    weight (t+1) ≤ 6.40017 * 0.877 * 0.802 *
      ((Warning3.kUnits (t+1) : ℝ) / Warning3.rowScale) := by
  have h := k_floor ⟨t, mem_range.mp ht⟩
  have h' := (Int.cast_le (R := ℝ)).mpr h
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at h'
  change _ ≤ 10000 * (Warning3.kUnits (t+1) : ℝ) at h'
  have hx := mem_range.mp ht
  interval_cases t <;> norm_num [Warning3.rowScale, weight] at h' ⊢ <;> linarith only [h']

private theorem warning_rate (j : ℕ) : warningUpperRate 6.40018 0.4292 0.405 j ≤ 0.13 := by
  unfold warningUpperRate
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans (by norm_num)

private theorem w0_bound (j : ℕ) :
    w (j+1) 0 ≤ 6.40017*(1-2*0.4292)* highBluePsi (warningUpperRate 6.40018 0.4292 0.405 j) := by
  have hh : 0.937 ≤ highBluePsi 0.13 := by
    apply pricePsi_floor (n:=6) <;>
      norm_num [priceExpCenter,priceExpError,sum_range_succ,Nat.factorial]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh.trans
    (highBluePsi_antitone (warning_rate j))) (by norm_num))
  norm_num [w,weight]

private theorem w_bound (j t : ℕ) (ht : t ∈ range 3) :
    w (j+1) (t+1) ≤ 6.40017 * Real.exp (-warningUpperRate 6.40018 0.4292 0.405 j) *
      0.802 * ((Warning3.kUnits (t+1) : ℝ) / Warning3.rowScale) := by
  have hh := (priceExp_bounds (x := -0.13) (n:=6) (by norm_num) (by decide)).1
  norm_num [priceExpCenter,priceExpError,sum_range_succ,Nat.factorial] at hh
  have he : 0.877 ≤ Real.exp (-warningUpperRate 6.40018 0.4292 0.405 j) :=
    (show 0.877 ≤ Real.exp (-0.13) by linarith only [hh]).trans
      (Real.exp_le_exp.mpr (neg_le_neg (warning_rate j)))
  have hp : 0 ≤ weight (t+1) := by unfold weight; split <;> norm_num
  have hk := k_bound ht
  have hn := nonneg_of_mul_nonneg_right (hp.trans hk) (by norm_num)
  simp only [w,Nat.succ_ne_zero,ite_false]
  exact hk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num)) (by norm_num)) hn)

def charge (ν : ChannelLaw) (j : ℕ) : ℝ :=
  ∑ t ∈ range 4, weight t * highBlueMomentGap ν j t

theorem charge_nn (ν : ChannelLaw) (j : ℕ) : 0 ≤ charge ν j := by
  exact sum_nonneg fun t _ => mul_nonneg (by unfold weight; split <;> norm_num)
    (highBlueMomentGap_nonneg ν j t)

private theorem actual_charge (ν : ChannelLaw) (j : ℕ) (hj : 0 < j) :
    warningFiniteRow P ν 3 w (warningShift P 3 w) j = charge ν j := by
  simpa only [sub_self,add_zero,w,hj.ne',ite_false,charge] using
    warningFiniteRow_decomp P ν 3 w (warningShift P 3 w) j

set_option maxHeartbeats 2000000 in
theorem quadratic_cut {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hl : 0.405 ≤ mixed ν 2 0) (hu : mixed ν 2 0 ≤ 0.411) :
    charge ν 1 + 0.045 * charge ν 2 +
      (∑ j ∈ range 12, charge ν (j+2)^2 / (1-2*0.4291990799)) +
      0.408 - 0.4292 + ((mixed ν 2 0)^2-0.408^2-0.006^2/4)/(2*0.408) ≤ 0 := by
  have hp : 0.09 ≤ selected_first_hit_floor 0.411 := by
    have h := (priceExp_bounds (x := -(6.40017*(0.4291990799^2-0.411^2))) (n:=5)
      (by norm_num) (by decide)).2
    norm_num [priceExpCenter,priceExpError,sum_range_succ,Nat.factorial] at h
    unfold selected_first_hit_floor
    linarith only [h]
  have hm := selected_high_box_cut hcal hfix (l:=0.405) (h:=0.411)
    (by norm_num) ⟨hl,hu⟩ (by norm_num) 12 3 (by decide)
    w (warningShift P 3 w) (fun _=>0)
    (by intro j t; unfold w; split_ifs; exact le_rfl; unfold weight; split <;> norm_num)
    (fun _=>by simp [w]) w0_bound w_bound (fun _=>le_rfl) (fun _=>by simp)
  dsimp only at hm
  rw [actual_charge ν 1 (by norm_num),actual_charge ν 2 (by norm_num)] at hm
  have he (j : ℕ) : warningFiniteRow P ν 3 w (warningShift P 3 w) (j+2) =
      charge ν (j+2) := actual_charge ν (j+2) (by omega)
  simp only [he, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hm
  linarith only [hm, mul_le_mul_of_nonneg_right hp (charge_nn ν 2)]

end Response.SATSign.MidCut
