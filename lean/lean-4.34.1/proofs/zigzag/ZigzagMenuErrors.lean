module

public import ZigzagMenuCost
public import ZigzagShadowDiscard
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

def adjust (a : ℕ) (D : ℝ) := (a:ℝ)^2 + (a+1:ℝ)*(3*D)
def shrink (n a b : ℕ) (D : ℝ) := (b:ℝ)*(D*a+b)/n

theorem shrink_bound (hn : 0 < n) (h : b ≤ x) (hx : x ≤ n)
    (hs : ((n-x:ℕ):ℝ) ≤ D*a) :
    expected x b ≤ expected n b ∧
    expected n b - expected x b ≤ shrink n a b D * expected n b := by
  have ht := Indexed.rate_base n (n-x) b (by omega) hn
  rw [Nat.sub_sub_self hx,Nat.cast_sub (Nat.choose_mono _ hx)] at ht
  unfold expected shrink
  constructor
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_mono _ hx)) (by positivity)
  rw [← sub_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
      (by positivity)) (by positivity))) (by positivity)

theorem count_adjust (hk : narrow n a k) (hc : narrow n a (center n a))
    (hq : Dimensions n a k (s,0)) (hs : fits n a s)
    (hf : Shape a (sites n a (s,0)) (colors k (s,0)) (saddle n a k (s,0)) f)
    (hr : |(k:ℝ)-center n a| ≤ D) (ht : (s:ℝ) ≤ D) :
    |(f (a-1):ℝ)-topCount n a (center n a) 0| ≤ adjust a D := by
  have he : topCount n a k s =
      (colors k (s,0):ℝ)*p a (saddle n a k (s,0)) (a-1) := by
    have hj := hq.fit
    simp only at hj
    unfold fits at hs
    rw [mul_assoc] at hs
    simp [topCount, J, X, saddle, sites, colors,remnant, Nat.cast_sub (show s ≤ k by omega),
      Nat.cast_sub (show s*a ≤ n by omega)]
  apply (abs_sub_le _ (topCount n a k s) _).trans
  refine add_le_add ?_ ((top_variation hk.1 hc.1 hs).trans ?_)
  · rw [he,abs_le]
    constructor <;> linarith only [hf.top.1,hf.top.2,sq_nonneg (a:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hr,ht]) (by positivity)

#print axioms shrink_bound
#print axioms count_adjust
end Response.Zigzag.Replica.MenuAnchor
