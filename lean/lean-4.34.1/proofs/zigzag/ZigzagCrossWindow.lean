module

public import ZigzagCrossUpper
@[expose] public section

/-! Uniformly vanishing finite-size remainder for the two-residue bound.
The ambient vertex set and placement can vary independently of x. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

theorem cross_remainder_window {x k b : ℕ → ℕ} {a ε : ℝ} (h : Peak x b a)
    (hk : OrderAt x (fun i => (k i:ℝ)) 1) (ha : 1 < a) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f : ℕ, (f:ℝ) ≤ (x i:ℝ)*b i →
      crossRemainder (x i) (b i) (k i) f ≤ ε := by
  let β i := topTilt (x i) (k i) (b i)
  let X := OrderAt.base h.large
  let W := OrderAt.fixed h.large (show (0:ℝ) < 4 by norm_num)
  have hS : OrderAt x (fun i => topPoissonMean (x i) (k i) (b i)) (2-a) := by
    have e := (hk.nat 2).div h.amount
    norm_num at e
    exact e.cong (Eventually.of_forall fun i => (topPoissonMean_expected (x i) (k i) (b i)).symm)
  have hβ : OrderAt x β (1-a) := by
    simpa only [β,topTilt,show 2-a-1 = 1-a by ring] using hS.div hk
  let H i := 4*β i*k i*(b i:ℝ)^2/(x i:ℝ)^2
  have hH : OrderAt x H (-a) := by
    convert (((W.mul hβ).mul hk).mul (h.small.nat 2)).div (X.nat 2) using 1
    norm_num
    ring
  have hx := (W.mul (X.mul h.small)).mul hH
  have hy := (W.mul (X.nat 2)).mul (hH.nat 2)
  have hz := (hx.add hy h.large).zero h.large (max_lt (by norm_num; linarith) (by norm_num; linarith))
  filter_upwards [peak_geometry h,hβ.pos,hz.eventually (gt_mem_nhds ep)] with i geo bp hl f hf
  obtain ⟨xn,hb,hlt,_,_,_⟩ := geo
  let δ := β i*k i*((b i).choose 2:ℝ)/(ER.pairs (x i)).card
  have dn : 0 ≤ δ := by unfold δ; positivity
  have xp : 0 < (x i:ℝ) := by exact_mod_cast (show 0 < x i by omega)
  have dh : δ ≤ H i := by
    have hq : ((b i).choose 2:ℝ) ≤ (b i:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow (b i) 2
    unfold δ H
    calc
      _ ≤ β i*k i*(b i:ℝ)^2/(ER.pairs (x i)).card :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity)) (by positivity)
      _ ≤ β i*k i*(b i:ℝ)^2/((x i:ℝ)^2/4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pair_count_lower (by omega))
      _ = _ := by ring
  have hq : ((x i).choose 2:ℝ) ≤ (x i:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow (x i) 2
  exact le_trans (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 4)) dh dn (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 4))
      (pow_le_pow_left₀ dn dh 2) (sq_nonneg _) (by positivity))) hl.le

#print axioms cross_remainder_window
end Response.Zigzag.Replica.FibreRepair
