module

public import ZigzagPlacementScale
public import Response.Zigzag.Share
public import Response.Zigzag.Shift
@[expose] public section

/-! In the peak window the size-two placement term has order minus one.
The cap term is controlled using the expected number of independent
sets one size below the peak in the residual graph. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

private theorem previous_amount {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a) :
    OrderAt u (fun i => expected (u i) (b i-1)) (a+1) := by
  have size := (((h.amount.mul h.small).mul h.dyadic).div
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul h.denominator))
  rw [add_zero,zero_add,show a+2-1 = a+1 by ring] at size
  apply size.cong
  filter_upwards [h.lt, h.big.eventually (eventually_ge_atTop (1:ℝ))] with i hi hb
  rw [pred_count (by exact_mod_cast hb) hi.le, Nat.cast_sub (by omega : b i ≤ u i+1), Nat.cast_add, Nat.cast_one]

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

/-- A residual fraction bounded away from zero with a specified loss in
the exponent of the size-`b-1` independent-set mean. -/
theorem placementActivity_window_fraction {u b : ℕ → ℕ} {a s ρ d : ℝ} (h : Peak u b a)
    (hs : 0 < s) (hρ : (1/2:ℝ) ≤ ρ) (hd : 0 ≤ d) (cost : -(29/10:ℝ) * log ρ ≤ d) :
    ∀ᶠ i in atTop, ∀ (V U : Block (u i)) (P : Finset (Block (u i))) (k : ℕ),
      P ∈ parts V (b i) k → ρ*u i ≤ ((V.card-b i:ℕ):ℝ) → U.card = b i →
      placementActivity V U P ≤ (u i:ℝ)^(max (-1) (d-a)+s) := by
  let g₂ i := 8*(b i:ℝ)^3/u i
  let g₁ i := 4*(u i:ℝ)/((u i:ℝ)^(-d)*expected (u i) (b i-1))
  have base := OrderAt.base h.large
  have rate₂ : OrderAt u g₂ (-1) := by
    simpa only [g₂, mul_zero, zero_add, zero_sub] using
      ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<8)).mul (h.small.nat 3)).div base
  have rate₁ : OrderAt u g₁ (d-a) := by
    have e := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)).mul base).div
      ((base.power (-d)).mul (previous_amount h))
    convert e using 1
    ring
  have total := h.small.mul (rate₂.add rate₁ h.large)
  rw [zero_add] at total
  have compare := total.smaller (base.power (max (-1) (d-a)+s)) h.large (by linarith)
  have R₂ := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)).mul (h.small.nat 2)).smaller
    base h.large (by norm_num)
  have grow := (base.mul h.small).smaller
    (h.dyadic.div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<128))) h.large (by norm_num)
  have logBound : 2/log 2 < (29/10:ℝ) := (div_lt_iff₀ base_pos).mpr (by linarith [Real.log_two_gt_d9])
  filter_upwards [compare, R₂, grow, h.size.eventually (gt_mem_nhds logBound),
    (large_log.comp h.large).eventually (eventually_gt_atTop 0),
    h.big.eventually (eventually_ge_atTop (8:ℝ)), h.large.eventually (eventually_gt_atTop 0)]
    with i goal r₂ grow' size lg big pos V U P k hp room hu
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
  have cut : ∀ D ∈ P, D.card ≤ j-1 := by
    intro D hd
    have hD := (mem_Ico.mp (mem_filter.mp
      (mem_powerset.mp (mem_filter.mp hp).1 hd)).2).2
    omega
  have bound := placementActivity_le_endpoints U hp cut
    (by simpa only [hu] using between) (by simpa only [hu] using Nat.sub_le j 1)
    (by simpa only [hu] using good)
  rw [hu] at bound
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
  exact (bound.trans (mul_le_mul_of_nonneg_left (add_le_add two top) (Nat.cast_nonneg j))).trans goal.le

theorem placementActivity_window {u b : ℕ → ℕ} {a s : ℝ} (h : Peak u b a) (hs : 0 < s) :
    ∀ᶠ i in atTop, ∀ (V U : Block (u i)) (P : Finset (Block (u i))) (k : ℕ),
      P ∈ parts V (b i) k → 949*u i ≤ 1000*V.card → U.card = b i →
      placementActivity V U P ≤ (u i:ℝ)^(max (-1) (1/5-a)+s) := by
  have cost : -(29/10:ℝ) * log (47/50:ℝ) ≤ 1/5 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 1 / (47/50) by norm_num)
    rw [log_div (by norm_num) (by norm_num), log_one, zero_sub] at h
    norm_num at h
    linarith
  have short := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<1000)).mul h.small).smaller
    (OrderAt.base h.large) h.large (by norm_num)
  filter_upwards [placementActivity_window_fraction h hs (by norm_num : (1/2:ℝ) ≤ 47/50)
    (by norm_num : (0:ℝ) ≤ 1/5) cost, short]
    with i goal small V U P k hp large hu
  have r : (1000:ℝ)*b i ≤ u i := small.le
  have rnat : 1000*b i ≤ u i := by exact_mod_cast r
  have hcard : b i ≤ V.card := by omega
  apply goal V U P k hp _ hu
  have l : (949:ℝ)*u i ≤ 1000*V.card := by exact_mod_cast large
  rw [Nat.cast_sub hcard]
  linarith

end Response.Zigzag.Replica.FibreRepair
