module

public import Response.Regular.PriceLimit
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] {k t d E K : ℝ}
variable {r μ e V W : Labels C → ℝ}

def centreCost (r μ : Labels C → ℝ) := ∑ a, cost (r a) (μ a)

/-- Two pointwise estimates suffice. The two final summands pay for
exceptional hard and soft rows, respectively. -/
def PointwiseBounds (k K d t : ℝ) (r μ e V W G F : Labels C → ℝ) : Prop :=
  let z := reciprocalRoot k
  (∀ a, |F a| ≤ derivativeBase K k*z*V a + derivativeBase K k*z^2*W a +
    derivativeCap K k*e a) ∧
  (∀ a, 0 < r a →
    log (G a) - F a ≤
      d*t/48 * e a + k*centreCost r μ/64 * softRow a +
      remainderScale K k*((softRow a+z^2)*(V a)^2 + z^2*V a*W a + z^4*(W a)^2))

theorem absorb_prices {D D₀ E d t p I X : ℝ}
    (hb : t ≤ 1/2) (d0 : 0 ≤ D₀) (n : 0 ≤ D)
    (defD : D = D₀+d*E)
    (small : p ≤ t/24)
    (exceptions : I ≤ D₀/8 + d*t/24*E)
    (bound : X ≤ D₀/16 + I + p*D) :
    X ≤ D₀/4 + d*t/12*E := by
  linarith only [bound,exceptions,d0,mul_le_mul_of_nonneg_right hb d0,
    mul_le_mul_of_nonneg_right small n,congrArg (fun x => t*x) defD]

theorem pointwise_sum
    (ht : 0 < t) (hb : t ≤ 1/2) (hd : 0 ≤ d) (he : 0 ≤ E)
    (hk : 1 ≤ k) (hc : 0 ≤ K) (rn : ∀ a, 0 ≤ r a) (mn : ∀ a, 0 < μ a)
    (soft : (∑ a, r a*softRow a) ≤ 8/k)
    (errors : (∑ a, r a*e a) ≤ 2*E)
    (c : RowCosts k (centreCost r μ + d*E) r μ e V W)
    (small : localPrice (reciprocalRoot k) (derivativeBase K k)
      (derivativeCap K k) (remainderScale K k) ≤ t/24)
    (G F : Labels C → ℝ) (center : ∑ a, μ a * F a = 0)
    (point : PointwiseBounds k K d t r μ e V W G F) :
    (∑ a, r a * log (G a)) ≤ centreCost r μ/4 + d*t/12*E := by
  let z := reciprocalRoot k
  let D₀ := centreCost r μ
  let R := fun a => remainderScale K k*((softRow a+z^2)*(V a)^2 + z^2*V a*W a + z^4*(W a)^2)
  let I := fun a => if 0 < r a then d*t/48 * e a + k*D₀/64 * softRow a
    else log (G a) - F a - R a
  have d0 : 0 ≤ D₀ := Finset.sum_nonneg fun a _ => cost_nonneg (rn a) (mn a)
  have n := add_nonneg d0 (mul_nonneg hd he)
  have rem (a) : log (G a) - F a ≤ I a + R a := by
    unfold I
    split
    next h => exact point.2 a h
    next => rw [sub_add_cancel]
  have p := summed_price c rn mn hk rfl n (show 0 ≤ remainderScale K k by
    unfold remainderScale; positivity) G F I center point.1 rem
  refine absorb_prices hb d0 n rfl small ?_ p
  have row (a) : r a*I a = d*t/48 * (r a*e a) + k*D₀/64 * (r a*softRow a) := by
    unfold I
    split
    · ring
    next h => rw [le_antisymm (not_lt.mp h) (rn a)]; ring
  simp_rw [row,Finset.sum_add_distrib,← Finset.mul_sum]
  have u : 0 < k := by linarith
  rw [le_div_iff₀ u] at soft
  linarith only [mul_le_mul_of_nonneg_left errors (show 0 ≤ d*t by positivity),
    mul_le_mul_of_nonneg_right soft d0]

end Response.Regular
