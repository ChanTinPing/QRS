module

public import ZigzagProfileRoundMoment
@[expose] public section

/-! The tangent to exp at log 4 suffices on the full interval. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Residue FibreRepair Witness
variable {n c k x : ℕ} {y D : ℝ} {f : ℕ → ℕ} {P : Finset (Block n)}

theorem tangent_four (hd : 1.53 ≤ D) :
    5*D - 2.99 ≤ 1.84 * exp (D*log 2 - 0.035) := by
  have ht := add_one_le_exp (D*log 2 - 0.035 - 2*log 2)
  rw [exp_sub,show exp (2*log 2) = exp (log 2)^2 by rw [← exp_natCast_mul]; norm_num,exp_log (by norm_num : (0:ℝ)<2)] at ht
  linarith only [ht,log_two_lt_d9,hd,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ D by linarith)]

def priceFloor (D : ℝ) (c i : ℕ) :=
  (D*log 2 - 0.035 - ((c-i:ℕ):ℝ)*log 2)/2

theorem block_price {i : ℕ} (hi : 0 < i) (hic : i ≤ c)
    (hs : priceFloor D c i * i ≤ score x i) :
    (i:ℝ) * exp (-2 * score x i / i) ≤
      (c:ℝ) / exp (D*log 2 - 0.035) * 2^(c-i) := by
  have hp : 0 < (i:ℝ) := by positivity
  have h : -2 * score x i / i ≤ ((c-i:ℕ):ℝ)*log 2 - (D*log 2 - 0.035) := by
    rw [div_le_iff₀ hp]
    unfold priceFloor at hs
    linarith only [hs]
  refine (mul_le_mul (Nat.cast_le.mpr hic) (exp_le_exp.mpr h) (exp_pos _).le
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [exp_sub,exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)]
  ring

theorem bill_bound (hc : 6000 ≤ c) (hd : 1.53 ≤ avg c y) (hu : avg c y ≤ 2.59)
    (hf : Shape (c+1) x k y f) (hk : 200*((c+1:ℕ):ℝ)^2 ≤ k)
    (hx : 1.84*(c:ℝ)*k ≤ 1.85*x)
    (hp : ∀ A ∈ P, A.card ∈ Ico 1 (c+1))
    (hm : ∀ i ∈ Ico 1 (c+1), multiplicity P i = f i)
    (hs : ∀ A ∈ P, priceFloor (avg c y) c A.card * A.card ≤ score x A.card) :
    exponentialBill x P ≤ 1.85*x := by
  have he := sum_le_sum (s:=P) fun A hA => block_price
    (mem_Ico.mp (hp A hA)).1 (Nat.le_of_lt_succ (mem_Ico.mp (hp A hA)).2) (hs A hA)
  rw [← mul_sum,histogram_sum hp hm (fun i => (2:ℝ)^(c-i))] at he
  have hq : weightSum c f ≤ (k:ℝ)*(1.84 * exp (avg c y*log 2 - 0.035)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tangent_four hd) (Nat.cast_nonneg k))
    linarith only [hk,rounded_moment (by omega : 2 ≤ c) hf,
      mul_le_mul_of_nonneg_left (exp_moment hc hd hu) (Nat.cast_nonneg (α:=ℝ) k)]
  refine he.trans ((mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_)
  field_simp
  linarith only [hx]

#print axioms bill_bound
end Response.Zigzag.Replica.Profile
