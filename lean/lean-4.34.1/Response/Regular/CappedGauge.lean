module

public import Response.Regular.CappedGain
public import Response.Regular.Hellinger
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

structure CapReady (x y A B : ℝ) : Prop where
  input : 0 ≤ x
  reference : 0 ≤ y
  left : 4*y ≤ A
  right : 4*y ≤ B
  product : x*y ≤ A*B

variable {x y A B : ℝ}

theorem CapReady.swap (c : CapReady x y A B) : CapReady x y B A :=
  ⟨c.input,c.reference,c.right,c.left,c.product.trans_eq (mul_comm _ _)⟩

/-- With oriented masses r,s, an entry of size X and kernel J,
a common conditional cap P is sufficient under these three inequalities. -/
theorem cap_ready {x J r s P : ℝ} (hx : 0 ≤ x) (j : 0 ≤ J)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (u : 4*J*s ≤ P) (v : 4*J*r ≤ P) (w : J*x ≤ P^2) :
    CapReady x (J*(r*s)) (r*P) (s*P) := by
  refine ⟨hx,by positivity,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left u hr]
  · linarith only [mul_le_mul_of_nonneg_left v hs]
  · linarith only [mul_le_mul_of_nonneg_right w (mul_nonneg hr hs)]

theorem ready_of_bounds {x J r s P k : ℝ} (hx : 0 ≤ x) (j : 0 ≤ J)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hk : 0 < k) (h : 16/k ≤ P)
    (cap : J ≤ 2) (a : r ≤ 2/k) (b : s ≤ 2/k) (w : x ≤ 8/k^2) :
    CapReady x (J*(r*s)) (r*P) (s*P) := by
  have both (u : ℝ) (p : 0 ≤ u) (q : u ≤ 2/k) : 4*J*u ≤ P := by
    refine le_trans ?_ h
    rw [le_div_iff₀ hk] at q ⊢
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap p) hk.le,q]
  refine cap_ready hx j hr hs (both s hs b) (both r hr a) ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)
  rw [div_pow]
  have g := mul_le_mul_of_nonneg_right cap hx
  rw [le_div_iff₀ (sq_pos_of_pos hk)] at w ⊢
  linarith only [mul_le_mul_of_nonneg_right g (sq_nonneg k),w]

def cappedGauge (t x y A B : ℝ) (a b : Bool) :=
  if a || b then gauge t x y a b else capped x y A B

theorem cappedGauge_bounds {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2)
    (c : CapReady x y A B) (a b : Bool) :
    0 ≤ cappedGauge t x y A B a b ∧
    x*y ≤ cappedGauge t x y A B a b * cappedGauge t x y B A b a ∧
    cappedGauge t x y A B a b + cappedGauge t x y B A b a +
      t/3*(√x-√y)^2 ≤ x+y := by
  have ha := c.left
  have hd := c.right
  have hy := c.reference
  have g := gauge_bounds ht hb c.input hy a b
  unfold cappedGauge
  rw [Bool.or_comm b a]
  split
  · exact g
  · have p : 0 ≤ A := by linarith
    have q : 0 ≤ B := by linarith
    refine ⟨(capped_range c.input hy p q c.product).1,
      (capped_product c.input hy p q c.product).ge,?_⟩
    linarith only [capped_gain c.input hy ha hd,
      mul_le_mul_of_nonneg_right (show t/3 ≤ 1/2 by linarith) (sq_nonneg (√x-√y))]

theorem cappedGauge_distance {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2)
    (c : CapReady x y A B) (a b : Bool) :
    (√(cappedGauge t x y A B a b) - √y)^2 ≤ (√x-√y)^2 := by
  unfold cappedGauge
  split
  · exact gauge_distance ht hb c.input c.reference a b
  · exact soft_cap_distance c.input c.reference c.left c.right

end Response.Regular
