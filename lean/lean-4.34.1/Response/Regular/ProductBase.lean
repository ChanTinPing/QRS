module

public import Response.Regular.Marginal
public import Response.Regular.Perturbation
@[expose] public section

noncomputable section
namespace Response.Regular
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem row_mass (W P : J → ℝ) (norm : ∑ i, P i = 1) :
    ((∑ i, W i)-1)^2 ≤ Fintype.card J * ∑ i, (W i-P i)^2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1:ℝ)) (W-P)
  simp only [Pi.sub_apply, one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Finset.sum_sub_distrib, norm] at cs
  exact cs

private theorem add3 (x y z : ℝ) : (x+y-z)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (y+z),sq_nonneg (x+z)]

/-- A finite comparison with the product base in Warning II (9).
Use any one marginal for the mass error, even when c is the identity. -/
theorem product_perturbation (c : I → J) (x y : I → ℝ) (hard : I → Bool) (a : Bool)
    {t U R D : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2) (hu : 0 ≤ U)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (py : 0 < ∑ i, y i)
    (P : J → ℝ) (hP : ∀ j, 0 ≤ P j) (pP : ∑ j, P j = 1) (cP : ∀ j, P j ≤ U)
    (err : (∑ j, (fiber c y j - P j)^2) ≤ D) (mass : ((∑ i, y i)-1)^2 ≤ R) :
    let M := fun i => gauge t (x i) (y i) a (hard i)
    let g := fiber c (normalized M)
    let w := fiber c (normalized y)
    let Z := ∑ i, y i
    (0 < ∑ i, M i) → (∀ j, g j ≤ U) → (∀ j, w j ≤ U) →
    Z^2 * (∑ j, (g j-P j)^2) ≤ 3*(16*U*Z*distSq x y + D + R*U) := by
  intro M g w Z pm cg cw
  have yh : ∀ j, Z*w j = fiber c y j := by
    intro j
    unfold w fiber normalized
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · exact mul_div_cancel₀ _ py.ne'
    · exact mul_zero _
  have comp (j : J) : Z^2*(g j-P j)^2 ≤
      3*(Z^2*(g j-w j)^2 + (fiber c y j-P j)^2 + R*U*P j) := by
    have h := add3 (Z*(g j-w j)) (fiber c y j-P j) ((Z-1)*P j)
    rw [← yh j] at h ⊢
    have e : ((Z-1)*P j)^2 ≤ R*U*P j := by
      rw [mul_pow, mul_assoc R]
      exact mul_le_mul mass (by nlinarith [mul_le_mul_of_nonneg_right (cP j) (hP j)])
        (sq_nonneg _) ((sq_nonneg _).trans mass)
    linarith only [e,h]
  have top := Finset.sum_le_sum (s:=Finset.univ) fun j _ => comp j
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,pP,mul_one] at top
  have h : Z * (∑ j, (g j-w j)^2) ≤ 16*U*distSq x y :=
    normalized_perturbation c x y hard a ht hb hu hx hy py pm cg cw
  linarith only [top,err,mul_le_mul_of_nonneg_left h (show 0 ≤ Z from py.le)]

end Response.Regular
