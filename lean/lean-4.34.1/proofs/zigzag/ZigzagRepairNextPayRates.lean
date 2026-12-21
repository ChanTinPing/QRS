module

public import ZigzagRepairNextPay
public import ZigzagRepairNextPayment
public import ZigzagCellActivityRates
@[expose] public section

/-! Joint bounds for the unrestricted first contact and the restricted
second contact at the 4/3 transition. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

open Filter
variable {V U : Block n} {P : Finset (Block n)} {z : ℝ} {c : ℕ}

open scoped Topology
private theorem expected_residue {n x c : ℕ} (hn : 0 < n) (hc : c ≤ x) (hcx : c ≤ n)
    {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) (cost : -(29/10:ℝ) * log ρ ≤ d)
    (room : ρ*n ≤ ((x-c:ℕ):ℝ)) (size : (c:ℝ) ≤ (29/10)*log n) :
    (n:ℝ)^(-d) * expected n c ≤ expected x c := by
  have np : 0 < (n:ℝ) := by positivity
  have e : ρ ≤ ((x-c:ℕ):ℝ)/n := (le_div_iff₀ np).mpr room
  have bound : ρ^c ≤ (x.choose c:ℝ)/n.choose c :=
    (pow_le_pow_left₀ hρ.le e c).trans (choose_lower hn hc hcx)
  have log_lo : -(d/(29/10)) ≤ log ρ := by linarith
  have hln : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have power : (n:ℝ)^(-d) ≤ ρ^c := by
    rw [rpow_def_of_pos np, ← exp_log hρ, ← exp_natCast_mul]
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left log_lo (Nat.cast_nonneg c),
      mul_le_mul_of_nonneg_right size (div_nonneg hd (by norm_num : (0:ℝ) ≤ 29/10)), hln]
  have choose_pos : (0:ℝ) < n.choose c := by exact_mod_cast Nat.choose_pos hcx
  unfold expected
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ choose_pos).mp (power.trans bound)) (by positivity)


theorem weighted_window {u b : ℕ → ℕ} (h : Peak u b (4/3)) :
    ∀ᶠ i in atTop, ∀ V : Block (u i), 949*u i ≤ 1000*V.card →
      b i < V.card ∧
      (u i:ℝ)^(0.88:ℝ)*placementTerm V.card (b i) (b i-1) 2 +
      ((u i:ℝ)^(0.88:ℝ))^2*(∑ j ∈ Ico 3 (b i-1), placementTerm V.card (b i) (b i-1) j) ≤ 1 := by
  let d := (1/5:ℝ)
  let a := (4/3:ℝ)
  have hd : 0 ≤ d := by norm_num [d]
  have hρ : (1/2:ℝ) ≤ 47/50 := by norm_num
  have cost : -(29/10:ℝ) * log (47/50:ℝ) ≤ 1/5 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 1 / (47/50) by norm_num)
    rw [log_div (by norm_num) (by norm_num), log_one, zero_sub] at h
    norm_num at h
    linarith
  have short := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<1000)).mul h.small).smaller
    (OrderAt.base h.large) h.large (by norm_num)

  let g₂ i := 8*(b i:ℝ)^3/u i
  let g₁ i := 4*(u i:ℝ)/((u i:ℝ)^(-d)*expected (u i) (b i-1))
  have base := OrderAt.base h.large
  have rate₂ : OrderAt u g₂ (-1) := by
    simpa only [g₂, mul_zero, zero_add, zero_sub] using
      ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<8)).mul (h.small.nat 3)).div base
  have rate₁ : OrderAt u g₁ (d-a) := by
    have e := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)).mul base).div
      ((base.power (-d)).mul (peak_expected_previous h))
    convert e using 1
    unfold a
    ring

  have W (C : ℝ) (p : 0 < C) := OrderAt.fixed h.large p
  have z := base.power 0.88
  have A := rate₂.mul (((W 8 (by norm_num)).mul (h.small.nat 2)).div base)
  have B := rate₁.mul ((((W 4 (by norm_num)).mul h.small).mul base).div h.dyadic)
  have total := (z.mul rate₂).add ((z.nat 2).mul (h.small.mul (A.add B h.large))) h.large
  have compare := total.smaller (W 1 zero_lt_one) h.large (by norm_num [d,a,max_def])
  have R₂ := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)).mul (h.small.nat 2)).smaller
    base h.large (by norm_num)
  have grow := (base.mul h.small).smaller
    (h.dyadic.div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<128))) h.large (by norm_num)
  have logBound : 2/log 2 < (29/10:ℝ) := (div_lt_iff₀ base_pos).mpr (by linarith [Real.log_two_gt_d9])
  filter_upwards [compare, short, R₂, grow, h.size.eventually (gt_mem_nhds logBound),
    (large_log.comp h.large).eventually (eventually_gt_atTop 0),
    h.big.eventually (eventually_ge_atTop (8:ℝ)), h.large.eventually (eventually_gt_atTop 0)]
    with i goal small r₂ grow' size lg big pos V large

  have room : (47/50:ℝ)*u i ≤ ((V.card-b i:ℕ):ℝ) := by
    have r : (1000:ℝ)*b i ≤ u i := small.le
    have rnat : 1000*b i ≤ u i := by exact_mod_cast r
    have hcard : b i ≤ V.card := by omega
    have l : (949:ℝ)*u i ≤ 1000*V.card := by exact_mod_cast large
    rw [Nat.cast_sub hcard]
    linarith
  let x := V.card
  let j := b i
  have hj : 8 ≤ j := by exact_mod_cast big
  have xle : x ≤ u i := by
    have hh := card_le_univ V
    rwa [Fintype.card_fin] at hh
  have room' : (u i:ℝ)/2 ≤ ((x-j:ℕ):ℝ) := by
    rw [div_eq_mul_inv, mul_comm, show (2:ℝ)⁻¹ = 1/2 by norm_num]
    exact (mul_le_mul_of_nonneg_right hρ (by positivity)).trans room
  have between : j < x := by
    have hpos : (0:ℝ) < ((x-j:ℕ):ℝ) := lt_of_lt_of_le (by positivity) room'
    exact Nat.lt_of_sub_pos (by exact_mod_cast hpos)
  have sq : 2*(j:ℝ)^2 ≤ ((x-j:ℕ):ℝ) := by linarith only [r₂,room']
  have good : ((x-j:ℕ):ℝ) * ((j-1+1:ℕ):ℝ) ≤ (2:ℝ)^((j-1)-6) := by
    rw [Nat.sub_add_cancel (by omega), Nat.sub_sub]
    have dy : (2:ℝ)^(j-7) = (2:ℝ)^j / 128 := by
      rw [pow_sub₀ (2:ℝ) (by norm_num) (by omega : 7 ≤ j)]
      norm_num [div_eq_mul_inv]
    rw [dy]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le x j).trans xle)
      (Nat.cast_nonneg j)).trans grow'.le

  have two : placementTerm x j (j-1) 2 ≤ g₂ i := placementTerm_two_le pos xle room'
  have mass : (u i:ℝ)^(-d) * expected (u i) (j-1) ≤ expected x (j-1) := by
    refine expected_residue pos (by omega) (by omega) (lt_of_lt_of_le (by norm_num) hρ) hd cost ?_ ?_
    · exact room.trans (Nat.cast_le.mpr (by omega : x-j ≤ x-(j-1)))
    · have hsize := (div_lt_iff₀ lg).mp size
      exact (Nat.cast_le.mpr (Nat.sub_le j 1)).trans hsize.le
  have top : placementTerm x j (j-1) (j-1) ≤ g₁ i := by
    refine (placementTerm_top_le (by omega) between sq).trans ?_
    unfold g₁
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr xle) (by norm_num))
      (mul_pos (rpow_pos_of_pos (by positivity) _) (by
        unfold expected
        exact div_pos (by exact_mod_cast Nat.choose_pos (show j-1 ≤ u i by omega)) (by positivity))) mass

  refine ⟨between,?_⟩
  have intm := subterminal pos xle (by omega : 5 ≤ j) room' good two top
  apply le_trans _ goal.le
  exact add_le_add (mul_le_mul_of_nonneg_left two (by positivity))
    (mul_le_mul_of_nonneg_left intm (sq_nonneg _))


end Response.Zigzag.Replica.FibreRepair
