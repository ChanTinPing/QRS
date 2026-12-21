module

public import Response.Regular.Hellinger
public import Response.Regular.Gibbs
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

theorem hellinger_group (c : I → J) (x y : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    distSq (fiber c x) (fiber c y) ≤ distSq x y := by
  let z := fun (g : I → ℝ) j i => if c i = j then g i else 0
  have bound (j : J) : (√(fiber c x j) - √(fiber c y j))^2 ≤
      ∑ i, if c i = j then (√(x i)-√(y i))^2 else 0 := by
    have h := hellinger_total (z x j) (z y j)
      (fun i => by unfold z; split; exact hx _; exact le_rfl)
      (fun i => by unfold z; split; exact hy _; exact le_rfl)
    refine h.trans_eq (Finset.sum_congr rfl (fun i _ => ?_))
    by_cases e : c i = j <;> simp [e,z]
  have g := Finset.sum_le_sum (s := Finset.univ) fun j _ => bound j
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at g
  simpa only [distSq,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using g

omit [DecidableEq J] in
theorem capped_distance (x y : J → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {U : ℝ} (cx : ∀ i, x i ≤ U) (cy : ∀ i, y i ≤ U) :
    (∑ i, (x i - y i)^2) ≤ 4*U*distSq x y := by
  unfold distSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h : (√(x i)+√(y i))^2 ≤ 4*U := by
    nlinarith [sq_sqrt (hx i), sq_sqrt (hy i),sq_nonneg (√(x i)-√(y i)), cx i, cy i]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [← mul_pow]
  congr 1
  nlinarith [sq_sqrt (hx i), sq_sqrt (hy i)]

/-- Warning II §3.1. A common bound for joint cells and both marginals,
with no inverse power of the mass of the tilted row. -/
theorem normalized_perturbation (c : I → J) (x y : I → ℝ) (hard : I → Bool) (a : Bool)
    {t U : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2) (hu : 0 ≤ U)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (py : 0 < ∑ i, y i) :
    let M := fun i => gauge t (x i) (y i) a (hard i)
    let g := fiber c (normalized M)
    let w := fiber c (normalized y)
    (0 < ∑ i, M i) → (∀ j, g j ≤ U) → (∀ j, w j ≤ U) →
    (∑ i, y i) * (∑ j, (g j-w j)^2) ≤ 16*U*distSq x y := by
  intro M g w pm cg cw
  have hm (i) : 0 ≤ M i := (gauge_bounds ht hb (hx i) (hy i) a (hard i)).1
  have ng (i) : 0 ≤ normalized M i := div_nonneg (hm i) pm.le
  have nw (i) : 0 ≤ normalized y i := div_nonneg (hy i) py.le
  have gx (j) : 0 ≤ g j :=
    Finset.sum_nonneg fun i _ => by split; exact ng _; exact le_rfl
  have wy (j) : 0 ≤ w j :=
    Finset.sum_nonneg fun i _ => by split; exact nw _; exact le_rfl
  have cap := capped_distance g w gx wy cg cw
  have hg : distSq g w ≤ distSq (normalized M) (normalized y) :=
    hellinger_group c _ _ ng nw
  have eq := normalization M y hm hy pm py
  have b : distSq M y ≤ distSq x y := Finset.sum_le_sum fun i _ =>
    gauge_distance ht hb (hx i) (hy i) a (hard i)
  have h := (mul_le_mul_of_nonneg_left hg py.le).trans
    (eq.trans (mul_le_mul_of_nonneg_left b (by norm_num)))
  linarith only [mul_le_mul_of_nonneg_left cap py.le,mul_le_mul_of_nonneg_left h hu]

end Response.Regular
