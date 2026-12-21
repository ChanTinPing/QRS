module

public import Response.Regular.Gauge
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

/-- The product and sum conditions force each directed mass to lie
between the two input masses. -/
theorem between_mass {x y u v : ℝ} (hu : 0 ≤ u) (prod : x*y ≤ u*v)
    (sum : u+v ≤ x+y) : min x y ≤ u ∧ u ≤ max x y := by
  have h : (u-x)*(u-y) ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left sum hu]
  constructor
  · by_contra! lt
    obtain ⟨a,b⟩ := lt_min_iff.mp lt
    exact h.not_gt (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  · by_contra! lt
    obtain ⟨a,b⟩ := max_lt_iff.mp lt
    exact h.not_gt (mul_pos (by linarith) (by linarith))

theorem gauge_distance {t x y : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : Bool) :
    (√(gauge t x y a b)-√y)^2 ≤ (√x-√y)^2 := by
  obtain ⟨hu,pr,sm⟩ := gauge_bounds ht hb hx hy a b
  have s : gauge t x y a b + gauge t x y b a ≤ x+y :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))).trans sm
  obtain ⟨lo,hi⟩ := between_mass hu pr s
  rcases le_total x y with h|h
  · rw [min_eq_left h] at lo
    rw [max_eq_right h] at hi
    nlinarith [sqrt_le_sqrt lo,sqrt_le_sqrt hi]
  · rw [min_eq_right h] at lo
    rw [max_eq_left h] at hi
    nlinarith [sqrt_le_sqrt lo,sqrt_le_sqrt hi]

variable {I J : Type*} [Fintype I] [Fintype J]

def distSq (x y : I → ℝ) := ∑ i, (√(x i)-√(y i))^2

theorem hellinger_total (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (√(∑ i, x i)-√(∑ i, y i))^2 ≤ distSq x y := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(x i)) (fun i => √(y i))
  simp only [sq_sqrt (hx _),sq_sqrt (hy _)] at cs
  have prod : (∑ i, √(x i)*√(y i)) ≤ √(∑ i,x i) * √(∑ i,y i) := by
    rw [← sqrt_mul (Finset.sum_nonneg fun i _ => hx i)]
    exact (le_abs_self _).trans (by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt cs)
  unfold distSq
  simp only [sub_sq,sq_sqrt (hx _),sq_sqrt (hy _),
    sq_sqrt (Finset.sum_nonneg fun i _ => hx i),
    sq_sqrt (Finset.sum_nonneg fun i _ => hy i),Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  linarith only [prod]

theorem hellinger_marginal (x y : I × J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    distSq (fun i => ∑ j, x (i,j)) (fun i => ∑ j, y (i,j)) ≤ distSq x y := by
  unfold distSq
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ => hellinger_total (fun j => x (i,j)) (fun j => y (i,j))
    (fun _ => hx _) (fun _ => hy _)

def normalized (x : I → ℝ) (i : I) := x i / ∑ j, x j

theorem normalization (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (px : 0 < ∑ i, x i) (py : 0 < ∑ i, y i) :
    (∑ i, y i) * distSq (normalized x) (normalized y) ≤ 4 * distSq x y := by
  unfold distSq normalized
  rw [Finset.mul_sum]
  have each (i : I) : (∑ j, y j) * (√(x i / ∑ j, x j)-√(y i / ∑ j, y j))^2 ≤
      2 * ((√(x i)-√(y i))^2 +
        x i / (∑ j,x j) * (√(∑ j,x j)-√(∑ j,y j))^2) := by
    have sx := sqrt_pos.mpr px
    have sy := sqrt_pos.mpr py
    have b : (∑ j,y j) * (√(x i / ∑ j, x j)-√(y i / ∑ j, y j))^2 =
        ((√(x i)-√(y i)) - √(x i / ∑ j,x j)*(√(∑ j,x j)-√(∑ j,y j)))^2 := by
      conv_lhs => lhs; rw [← sq_sqrt py.le]
      simp only [sqrt_div (hx i),sqrt_div (hy i)]
      field_simp
      ring
    rw [b,← sq_sqrt (div_nonneg (hx i) px.le),← mul_pow]
    rw [sqrt_sq (sqrt_nonneg _)]
    nlinarith [sq_nonneg ((√(x i)-√(y i)) + √(x i / ∑ j,x j)*(√(∑ j,x j)-√(∑ j,y j)))]
  refine (Finset.sum_le_sum fun i _ => each i).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul,
    mul_inv_cancel₀ px.ne',one_mul]
  have h := hellinger_total x y hx hy
  unfold distSq at h
  linarith

end Response.Regular
