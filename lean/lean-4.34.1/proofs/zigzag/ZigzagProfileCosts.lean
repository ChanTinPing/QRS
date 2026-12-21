module

public import ZigzagProfileFamily
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue
variable {u B : ℕ → ℕ} {n b k j : ℕ} {a v w : ℝ}

structure Costs (n b : ℕ) (a w : ℝ) : Prop where
  scale : ∀ x : ℕ, n ≤ 2*x → x ≤ n → ScaleFits b x
  near : |core n b - (1-a*log 2/2)| < 0.0004
  pow : (n:ℝ) ≤ 2^b
  many : ∀ j : ℕ, (n:ℝ) ≤ 8*(b:ℝ)*j → roomy b j
  big : 1600*(b:ℝ)^3 ≤ n
  loss : 10*(b:ℝ)^3 ≤ w/2

theorem costs (h : Peak u B a) (hv : 0 < v) :
    ∀ᶠ i in atTop, Costs (u i) (B i) a ((u i:ℝ)^v/2) := by
  have hn := OrderAt.base h.large
  have hb := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<1600)).mul (h.small.nat 3)).smaller
    hn h.large (by norm_num)
  have hl := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<10)).mul (h.small.nat 3)).smaller
    (((hn.power v).div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2))).div
      (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2))) h.large (by linarith)
  filter_upwards [scales h,(Metric.tendsto_nhds.mp (core_limit h) 0.0004 (by norm_num)),
    hn.smaller h.dyadic h.large (by norm_num),roomy_window h,hb,hl]
    with i hs he hp hr hb' hl'
  rw [Real.dist_eq] at he
  exact ⟨hs,he,hp.le,hr,hb'.le,hl'.le⟩

theorem Costs.enough (h : Costs n b a w) (hb : 50 ≤ b) (hj : (n:ℝ) ≤ 8*(b:ℝ)*j) :
    200*(b:ℝ)^2 ≤ j := by
  apply le_of_mul_le_mul_left _ (show 0 < (8:ℝ)*b by positivity)
  linarith only [h.big,hj]

theorem Costs.penalty (h : Costs n b a w) (hb : 50 ≤ b)
    (hk : k ≤ n) (hj : j ≤ k) (hp : 0 < j) :
    2*log k + b*Profile.penalty b j ≤ w/2 := by
  have hj' : (0:ℝ)<j := by positivity
  have hl := log_le_log hj' (Nat.cast_le.mpr hj)
  have hh := log_le_log (hj'.trans_le (Nat.cast_le.mpr hj)) (Nat.cast_le.mpr hk)
  have he := (h.scale n (by omega) le_rfl).hi
  have hx : (50:ℝ) ≤ b := by exact_mod_cast hb
  have hu : log (k:ℝ) ≤ b := by
    linarith only [he,hh,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) b),hx]
  unfold Profile.penalty
  refine le_trans ?_ h.loss
  nlinarith only [hu,hx,mul_le_mul_of_nonneg_left (hl.trans hu) (Nat.cast_nonneg (α:=ℝ) b),
    mul_le_mul_of_nonneg_right hx (sq_nonneg (b:ℝ)),sq_nonneg ((b:ℝ)-1)]

#print axioms costs
#print axioms Costs.penalty
end Response.Zigzag.Replica.Profile
