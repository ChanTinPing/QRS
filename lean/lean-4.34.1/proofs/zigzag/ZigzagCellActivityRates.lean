module

public import ZigzagCellActivityEndpoints
public import ZigzagPlacementWindow
@[expose] public section

/-! The total activity of intermediate cells in the peak window. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

def scaledPlacementTerm (x b j : ℕ) : ℝ := ((x:ℝ)/b)*placementTerm x b b j

theorem scaledPlacementTerm_nonneg (x b j : ℕ) : 0 ≤ scaledPlacementTerm x b j := by
  unfold scaledPlacementTerm placementTerm
  positivity

theorem scaledPlacementTerm_intermediate_le {x b i : ℕ} (hx : 0 < x) (hb : 4 ≤ b)
    (room : (x:ℝ)/2 ≤ ((x-b:ℕ):ℝ)) (sq : 2*(b:ℝ)^2 ≤ ((x-b:ℕ):ℝ))
    (boost : ((x-b:ℕ):ℝ)*((b+1:ℕ):ℝ) ≤ (2:ℝ)^(b-6))
    (hi : 3 ≤ i) (hib : i < b) :
    scaledPlacementTerm x b i ≤ 64*(b:ℝ)^4/x + 2*(x:ℝ)^2/expected x (b-1) := by
  have d : 0 < ((x-b:ℕ):ℝ) := by linarith [show 0 < (x:ℝ) by exact_mod_cast hx]
  have lt : b < x := Nat.lt_of_sub_pos (by exact_mod_cast d)
  have h := placementTerm_le_endpoints_between lt (le_refl b) boost
    (show 2 ≤ 3 by decide) hi (show i ≤ b-1 by omega) (Nat.sub_le b 1)
  have m := mul_le_mul_of_nonneg_left h (show 0 ≤ (x:ℝ)/b by positivity)
  rw [mul_max_of_nonneg _ _ (show 0 ≤ (x:ℝ)/b by positivity)] at m
  refine m.trans (max_le ?_ ?_)
  · exact (scaledPlacementTerm_three_le (by omega) hx room).trans (le_add_of_nonneg_right (by unfold expected; positivity))
  · exact (scaledPlacementTerm_below_le (by omega) lt sq).trans (le_add_of_nonneg_left (by positivity))

theorem peak_expected_previous {x b : ℕ → ℕ} {a : ℝ} (h : Peak x b a) :
    OrderAt x (fun i => expected (x i) (b i-1)) (a+1) := by
  have rate := (((h.amount.mul h.small).mul h.dyadic).div
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)).mul h.denominator))
  rw [add_zero,zero_add,show a+2-1 = a+1 by ring] at rate
  apply rate.cong
  filter_upwards [h.lt,h.big.eventually (eventually_ge_atTop (1:ℝ))] with i hx hb
  rw [pred_count (by exact_mod_cast hb) hx.le,Nat.cast_sub (by omega : b i ≤ x i+1),
    Nat.cast_add,Nat.cast_one]

theorem peak_geometry {x b : ℕ → ℕ} {a : ℝ} (h : Peak x b a) :
    ∀ᶠ i in atTop, 0 < x i ∧ 4 ≤ b i ∧ b i < x i ∧
      (x i:ℝ)/2 ≤ ((x i-b i:ℕ):ℝ) ∧ 2*(b i:ℝ)^2 ≤ ((x i-b i:ℕ):ℝ) ∧
      ((x i-b i:ℕ):ℝ)*((b i+1:ℕ):ℝ) ≤ (2:ℝ)^(b i-6) := by
  let X := OrderAt.base h.large
  have small := h.small.smaller (X.div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2))) h.large (by norm_num)
  have square := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)).mul (h.small.nat 2)).smaller X h.large (by norm_num)
  have grow := (X.mul (h.small.add (OrderAt.fixed h.large (by norm_num : (0:ℝ)<1)) h.large)).smaller
    (h.dyadic.div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<64))) h.large (by norm_num)
  filter_upwards [h.lt,h.large.eventually (eventually_gt_atTop 0),h.big.eventually (eventually_ge_atTop (6:ℝ)),
    small,square,grow] with i lt xp hb hsmall hsq hg
  have hb' : 6 ≤ b i := by exact_mod_cast hb
  have H : (x i:ℝ)/2 ≤ ((x i-b i:ℕ):ℝ) := by
    change (b i:ℝ) < (x i:ℝ)/2 at hsmall
    rw [Nat.cast_sub lt.le]
    linarith
  refine ⟨xp,by omega,lt,H,by linarith only [H,hsq],?_⟩
  have dy : (2:ℝ)^(b i-6) = (2:ℝ)^(b i)/64 := by rw [pow_sub₀ _ (by norm_num) hb']; norm_num [div_eq_mul_inv]
  rw [dy]
  push_cast
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)).trans hg.le

theorem scaledPlacementTerm_intermediate_window {x b : ℕ → ℕ} {a ε : ℝ}
    (h : Peak x b a) (ha : 1 < a) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∑ j ∈ Ico 3 (b i), scaledPlacementTerm (x i) (b i) j ≤ ε := by
  let X := OrderAt.base h.large
  have G := (OrderAt.fixed h.large (by norm_num : (0:ℝ)<64)).mul (h.small.nat 4) |>.div X
  have H := (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul (X.nat 2) |>.div (peak_expected_previous h)
  have HG := h.small.mul (G.add H h.large)
  have q := HG.zero h.large (by
    simp only [zero_add,Nat.cast_ofNat,mul_zero,zero_sub,mul_one]
    exact max_lt (by norm_num) (by linarith))
  filter_upwards [peak_geometry h,q.eventually (gt_mem_nhds ep)] with i hg budget
  obtain ⟨hx,hb,_,room,sq,boost⟩ := hg
  let B := 64*(b i:ℝ)^4/(x i:ℝ) + 2*(x i:ℝ)^2/expected (x i) (b i-1)
  have Bn : 0 ≤ B := by unfold B expected; positivity
  refine (sum_le_sum (g:=fun _ => B) fun j hj => ?_).trans ?_
  · have hJ := mem_Ico.mp hj
    exact scaledPlacementTerm_intermediate_le hx hb room sq boost hJ.1 hJ.2
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) Bn).trans ?_
  exact budget.le

end Response.Zigzag.Replica.FibreRepair
