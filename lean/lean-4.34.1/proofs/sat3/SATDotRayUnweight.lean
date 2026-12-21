module

public import SATDotRayCompound
public import Mathlib.Data.Nat.Choose.Cast
@[expose] public section
noncomputable section
namespace Response.SATModel.Field.Mesh.Ray
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology ENNReal
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

variable {P Q : Law}

theorem hit_sum (hp : Alive P) (n : ℕ) :
    (∑ i ∈ range n, hit P i) ≤ reciprocal P := by
  unfold hit reciprocal
  rw [←integral_finsetSum _ (by intro i _;exact SAT.compact_int (by fun_prop))]
  apply integral_mono_ae (SAT.compact_int (by fun_prop)) hp.2
  filter_upwards [hp.1] with x hx
  rw [SATSign.invValue,←one_div,le_div_iff₀ hx]
  have he := geom_sum_mul_neg (1-x.val) n
  rw [sub_sub_cancel] at he
  rw [he]
  exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr x.property.2) _)

theorem hit_decay (hp : Alive P) (hp' : Integrable invSq P.toMeasure)
    {i j : ℕ} (hi : i ≤ j) :
    (i:ℝ)^2 * hit P j ≤ 2 * invPrice P := by
  unfold hit invPrice
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_mono_ae (SAT.compact_int (by fun_prop)) (hp'.const_mul _)
  filter_upwards [hp.1] with x hx
  have ha := sub_nonneg.mpr x.property.2
  have hb := sub_le_self (1:ℝ) hx.le
  have h := single_le_sum (f:=fun a => x.val^a * (1-x.val)^(i+2-a) * ((i+2).choose a : ℝ))
    (s:=range (i+2+1)) (fun a _ => by positivity) (show 2 ∈ range (i+2+1) by simp)
  rw [←add_pow,show x.val + (1-x.val) = 1 by ring,Nat.add_sub_cancel,one_pow,Nat.cast_choose_two] at h
  push_cast at h
  rw [invSq,inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hm := pow_le_pow_of_le_one ha hb hi
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (sq_nonneg (i:ℝ))) (sq_nonneg x.val)
  refine he.trans ?_
  have hei : 0 ≤ x.val^2 * (1-x.val)^i * (3*(i:ℝ)+2) := by positivity
  linarith only [h,hei]

theorem late_sq (hp : Alive P) (hp' : Integrable invSq P.toMeasure)
    (i n : ℕ) :
    (i:ℝ)^2 * (∑ j ∈ range n, hit P (i+j+1)^2) ≤ 2 * invPrice P * reciprocal P := by
  have hh : (∑ j ∈ range n, hit P (i+j+1)) ≤ reciprocal P := by
    have hs := hit_sum hp ((i+1)+n)
    rw [sum_range_add] at hs
    simp only [show ∀ j : ℕ,i+1+j=i+j+1 by intros;omega] at hs
    exact (le_add_of_nonneg_left (sum_nonneg (fun j _ => (hit_mem P j).1))).trans hs
  have hpos : 0 ≤ invPrice P := integral_nonneg invSq_nonneg
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [sq (hit _ _),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hit_decay hp hp' (by omega)) (hit_mem P _).1

theorem early_sq (hp : Alive P) (hq : Alive Q) (n : ℕ) :
    (∑ j ∈ range n, (hit P (j+1)-hit Q (j+1))^2) ≤
      n * ‖spectrum P-spectrum Q‖^2 := by
  let f j := (hit P (j+1)-hit Q (j+1))^2 / ((j:ℝ)+1)
  have h : HasSum f (‖spectrum P-spectrum Q‖^2) := by
    rw [← real_inner_self_eq_norm_sq]
    refine (coord_inner _ _).congr_fun (fun i => ?_)
    unfold f
    rw [coord_sub,hit_coord hp,hit_coord hq,←sq]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((h.summable.sum_le_tsum (range n) (fun j _ => by unfold f;positivity)).trans h.tsum_eq.le)
    (Nat.cast_nonneg n))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  unfold f
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast mem_range.mp hj : (j:ℝ)+1 ≤ n) (sq_nonneg _)


theorem grid_sq (n : ℕ) :
    ∑ j ∈ range n, (hit (arm central trial) (j+1)-hit surrogate (j+1))^2 ≤
      (0.000000016:ℝ)^2 := by
  let C := arm central trial
  let H : ℕ := 500000000000
  let f := fun j => (hit C (j+1)-hit surrogate (j+1))^2
  have hu : ‖spectrum C-spectrum surrogate‖ ≤ 0.00000000000002 := verified_accurate
  have head := (early_sq central_live surrogate_alive H).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (Nat.cast_nonneg _))
  have hi : Integrable invSq trial.toMeasure := (deposit_int _ _).smul_measure ENNReal.ofReal_ne_top
  have hj : Integrable invSq surrogate.toMeasure := (deposit_int _ _).smul_measure ENNReal.ofReal_ne_top
  have hk : Integrable invSq C.toMeasure :=
    (arm_price hi (pad_pos (rates_band central_rates)).le).1
  have hi' := quoted_inv small small_mass (hl:=small_pos)
  have ui : (quote small 32 31:ℝ) ≤ 1199*10^22 := by
    exact_mod_cast (show quote small 32 31 ≤ 1199*10^22 by decide +kernel)
  have hs : reciprocal surrogate ≤ 12 := by unfold surrogate;linarith only [hi',ui]
  have headC := (late_sq central_live hk H n).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left compound_price (by norm_num)) central_reciprocal
      (reciprocal_nonneg _) (by norm_num))
  have headS := (late_sq surrogate_alive hj H n).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left small_price (by norm_num)) hs
      (reciprocal_nonneg _) (by norm_num))
  have tail : ∑ j ∈ range n, f (H+j) ≤ (∑ j ∈ range n, hit C (H+j+1)^2) +
      (∑ j ∈ range n, hit surrogate (H+j+1)^2) := by
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro j _
    unfold f
    nlinarith only [mul_nonneg (hit_mem C (H+j+1)).1 (hit_mem surrogate (H+j+1)).1]
  have ext : ∑ j ∈ range n, f j ≤ ∑ j ∈ range (H+n), f j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
  rw [sum_range_add] at ext
  change ∑ j ∈ range n, f j ≤ _
  change (∑ j ∈ range H, f j) ≤ _ at head
  change (H:ℝ)^2*(∑ j ∈ range n, hit C (H+j+1)^2) ≤ _ at headC
  have hv : (H:ℝ)=500000000000 := by norm_num [H]
  rw [hv] at head headC headS
  linarith only [ext,head,tail,headC,headS]

#print axioms grid_sq
end Response.SATModel.Field.Mesh.Ray
