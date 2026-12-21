module

public import ZigzagCellActivityRates
@[expose] public section

/-! Charging an exponential factor per point still leaves the
sizes between three and four fifths of the cap negligible. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

def smallCellRatio (x b : ℕ) (r : ℝ) : ℝ := r*(b:ℝ)^2/((x-b:ℕ):ℝ)

def middleCellRatio (x b : ℕ) (r : ℝ) : ℝ :=
  smallCellRatio x b r * (2:ℝ)^((2/5:ℝ)*b)

theorem charged_small_cell_le {x b j : ℕ} (hb : 0 < b) (hxb : b < x)
    (hj : 3 ≤ j) (hl : 5*j ≤ 4*b) {r : ℝ} (rn : 0 ≤ r)
    (small : smallCellRatio x b r ≤ 1) (middle : middleCellRatio x b r ≤ 1) :
    r^j*scaledPlacementTerm x b j ≤ ((x:ℝ)^2/b^2)*
      ((2:ℝ)^45*(smallCellRatio x b r)^3+(middleCellRatio x b r)^11) := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have dp : 0 < ((x-b:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hxb
  have desc : ((b-1).descFactorial (j-1):ℝ) ≤ (b:ℝ)^(j-1) := by
    exact_mod_cast ((b-1).descFactorial_le_pow (j-1)).trans (Nat.pow_le_pow_left (Nat.sub_le b 1) _)
  have bn : 0 ≤ smallCellRatio x b r := by unfold smallCellRatio; positivity
  have mnn : 0 ≤ middleCellRatio x b r := by
    unfold middleCellRatio
    exact mul_nonneg bn (rpow_nonneg (by norm_num) _)
  have c : r^j*scaledPlacementTerm x b j ≤ ((x:ℝ)^2/b^2)*
      ((smallCellRatio x b r)^j*(2:ℝ)^(j.choose 2)) := by
    unfold scaledPlacementTerm placementTerm smallCellRatio
    have binom : (b.choose j:ℝ) ≤ (b:ℝ)^j := by exact_mod_cast Nat.choose_le_pow b j
    calc
      _ ≤ r^j*(x/b*((b:ℝ)^j*x*(b:ℝ)^(j-1)*2^(j.choose 2)*(1/((x-b:ℕ):ℝ))^j)) := by gcongr
      _ = _ := by
        have E : (b:ℝ)^(j-1)*b = (b:ℝ)^j := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        have E' := (eq_div_iff bp.ne').mpr E
        rw [E',div_pow (1:ℝ),one_pow,div_pow (r*(b:ℝ)^2),mul_pow r,← pow_mul,two_mul,pow_add]
        field_simp [bp.ne',dp.ne']
  refine c.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  by_cases hj' : j ≤ 10
  · have h := mul_le_mul (pow_le_pow_of_le_one bn small hj)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ((Nat.choose_mono 2 hj').trans (by decide : (10:ℕ).choose 2 ≤ 45)))
      (by positivity) (by positivity)
    exact h.trans (by rw [mul_comm]; exact le_add_of_nonneg_right (pow_nonneg mnn _))
  · have lg : (j.choose 2:ℝ) ≤ (j:ℝ)*((2/5:ℝ)*b) := by
      have h : 5*(j:ℝ) ≤ 4*b := by exact_mod_cast hl
      rw [Nat.cast_choose_two]
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (show 0 ≤ (4:ℝ)*b-5*j by linarith),
        Nat.cast_nonneg (α:=ℝ) j]
    have pow_ : (2:ℝ)^(j.choose 2) ≤ ((2:ℝ)^((2/5:ℝ)*b))^j := by
      rw [← Real.rpow_natCast,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm ((2/5:ℝ)*b)]
      exact rpow_le_rpow_of_exponent_le (by norm_num) lg
    refine (mul_le_mul_of_nonneg_left pow_ (pow_nonneg bn _)).trans ?_
    rw [← mul_pow,← middleCellRatio]
    exact (pow_le_pow_of_le_one mnn middle (by omega : 11 ≤ j)).trans (le_add_of_nonneg_left (by positivity))

theorem charged_small_cell_budget {x b : ℕ → ℕ} {a r ε : ℝ}
    (h : Peak x b a) (rp : 0 < r) (ep : 0 < ε) :
    ∀ᶠ i in atTop,
      ∑ j ∈ (Ico 3 (b i)).filter (fun j => 5*j ≤ 4*b i), r^j*scaledPlacementTerm (x i) (b i) j ≤ ε := by
  let X := OrderAt.base h.large
  let K (c : ℝ) (p : 0 < c) := OrderAt.fixed h.large p
  have D : OrderAt x (fun i => ((x i-b i:ℕ):ℝ)) 1 := by
    have e := ((tendsto_const_nhds (x:=(1:ℝ))).sub h.little)
    rw [sub_zero] at e
    have rate := X.mul (OrderAt.times h.large zero_lt_one e)
    rw [add_zero] at rate
    apply rate.cong
    filter_upwards [h.lt] with i lt
    rw [Nat.cast_sub lt.le]
    have xp : (0:ℝ) < x i := by exact_mod_cast (show 0 < x i by omega)
    field_simp [xp.ne']
  have R₀ : OrderAt x (fun i => smallCellRatio (x i) (b i) r) (-1) := by
    simpa only [smallCellRatio,mul_zero,zero_add,zero_sub] using ((K r rp).mul (h.small.nat 2)).div D
  have R₁ : OrderAt x (fun i => middleCellRatio (x i) (b i) r) (-1/5) := by
    have e := R₀.mul (h.dyadic.power (2/5))
    rw [show (-1:ℝ)+(2/5)*2 = -1/5 by norm_num] at e
    apply e.cong
    apply Eventually.of_forall
    intro i
    change smallCellRatio (x i) (b i) r * ((2:ℝ)^(b i))^(2/5:ℝ) =
      smallCellRatio (x i) (b i) r * (2:ℝ)^((2/5:ℝ)*b i)
    rw [← Real.rpow_natCast (2:ℝ),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm ((b i:ℕ):ℝ)]
  have h₀ := R₀.smaller (K 1 zero_lt_one) h.large (by norm_num)
  have h₁ := R₁.smaller (K 1 zero_lt_one) h.large (by norm_num)
  have E := ((K ((2:ℝ)^45) (by positivity)).mul (R₀.nat 3)).add (R₁.nat 11) h.large
  have B := (h.small.mul ((X.nat 2).div (h.small.nat 2))).mul E
  have zero := B.zero h.large (by norm_num)
  filter_upwards [h.lt,h.big.eventually (eventually_gt_atTop 0), h₀,h₁,zero.eventually (gt_mem_nhds ep)] with
    i xb bp r₀ r₁ bound
  let U := ((x i:ℝ)^2/(b i:ℝ)^2)*
    ((2:ℝ)^45*(smallCellRatio (x i) (b i) r)^3+(middleCellRatio (x i) (b i) r)^11)
  have un : 0 ≤ U := by
    unfold U middleCellRatio smallCellRatio
    exact mul_nonneg (by positivity) (add_nonneg (by positivity)
      (pow_nonneg (mul_nonneg (by positivity) (rpow_nonneg (by norm_num) _)) _))
  refine (sum_le_sum (g:=fun _ => U) (fun j hj => ?_)).trans ?_
  · exact charged_small_cell_le (by exact_mod_cast bp) xb (mem_Ico.mp (mem_filter.mp hj).1).1 (mem_filter.mp hj).2
      rp.le r₀.le r₁.le
  rw [sum_const,nsmul_eq_mul]
  have z : ((Ico 3 (b i)).filter (fun j => 5*j ≤ 4*b i)).card ≤ b i :=
    (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z) un).trans ?_
  exact (le_of_eq (by unfold U; ring)).trans bound.le

end Response.Zigzag.Replica.FibreRepair
