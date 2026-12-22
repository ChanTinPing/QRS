module

public import SATDotNorthObjective
@[expose] public section

/-! A signed curvature certificate for the North quadratic.
Choose the appropriate ray in each coordinate after seeing the test point.
A zero radius is allowed on a ray excluded by the box. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite
open Finset Real

variable {I : Type} [Fintype I]

/-- The radius vector is a homogeneous witness, not necessarily a box radius. -/
theorem ray_form_le (B : I → I → ℝ) (D a u : I → ℝ)
    (hB : ∀ i j, B i j = B j i) (hn : ∀ i j, 0 ≤ B i j)
    (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, a i = 0 → u i = 0)
    (hrow : ∀ i, 0 < a i → ∑ j, B i j * a j ≤ D i * a i) :
    form B u ≤ ∑ i, D i * (u i)^2 := by
  let k := ∑ i, |u i| / a i
  have hnn (i : I) : 0 ≤ |u i| / a i := div_nonneg (abs_nonneg _) (ha i)
  have hk : 0 ≤ k := sum_nonneg fun i _ => hnn i
  let d (i : I) := k * a i
  have hbound (i : I) : |u i| ≤ d i := by
    rcases (ha i).eq_or_lt with h|h
    · simp [d, ← h, hz i h.symm]
    exact (div_le_iff₀ h).mp (single_le_sum (f := fun j => |u j| / a j)
      (fun j _ => hnn j) (mem_univ i))
  have h := weighted_radius_remainder B D d u hB (fun i => mul_nonneg hk (ha i)) hbound
  apply sub_nonpos.mp
  refine h.trans (sum_nonpos ?_)
  intro i _
  rcases (ha i).eq_or_lt with h|h
  · simp [d, ← h]
  have hdom : (∑ j, |B i j| * d j) ≤ D i * d i := by
    calc
      _ = k * ∑ j, B i j * a j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [abs_of_nonneg (hn i j)]
        unfold d
        ring
      _ ≤ k * (D i * a i) := mul_le_mul_of_nonneg_left (hrow i h) hk
      _ = _ := by unfold d; ring
  rw [max_eq_left (sub_nonpos.mpr hdom), mul_zero]

def rayPick (z p m : ℝ) : ℝ := if 0 ≤ z then p else m

def rayEntry (a x y : ℝ) : ℝ :=
  rayPick x (rayPick y (max a 0) (max (-a) 0)) (rayPick y (max (-a) 0) (max a 0))

def rayRow (A : I → I → ℝ) (p m : I → ℝ) (i : I) : ℝ :=
  ∑ j, (max (A i j) 0 * p j + max (-A i j) 0 * m j)

private theorem rayEntry_bound (a x y : ℝ) : a*x*y ≤ rayEntry a x y*|x| *|y| := by
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left a 0) (abs_nonneg x)) (abs_nonneg y)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left (-a) 0) (abs_nonneg x)) (abs_nonneg y)
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp only [rayEntry, rayPick, hx, hy, ite_true, ite_false]
  · exact le_trans (by rw [abs_of_nonneg hx,abs_of_nonneg hy]) hp
  · exact le_trans (by rw [abs_of_nonneg hx,abs_of_neg (not_le.mp hy)]; ring_nf; exact le_rfl) hm
  · exact le_trans (by rw [abs_of_neg (not_le.mp hx),abs_of_nonneg hy]; ring_nf; exact le_rfl) hm
  · exact le_trans (by rw [abs_of_neg (not_le.mp hx),abs_of_neg (not_le.mp hy)]; ring_nf; exact le_rfl) hp

theorem signed_cone_form (A : I → I → ℝ) (p m hp hm z : I → ℝ)
    (hA : ∀ i j, A i j = A j i) (np : ∀ i, 0 ≤ p i) (nm : ∀ i, 0 ≤ m i)
    (zp : ∀ i, 0 < z i → 0 < p i) (zm : ∀ i, z i < 0 → 0 < m i)
    (rp : ∀ i, 0 < p i → rayRow A p m i ≤ hp i * p i)
    (rm : ∀ i, 0 < m i → rayRow A m p i ≤ hm i * m i) :
    form A z ≤ ∑ i, rayPick (z i) (hp i) (hm i) * (z i)^2 := by
  let B i j := rayEntry (A i j) (z i) (z j)
  let a i := rayPick (z i) (p i) (m i)
  let D i := rayPick (z i) (hp i) (hm i)
  have hB (i j : I) : B i j = B j i := by
    unfold B rayEntry rayPick
    rw [hA i j]
    by_cases hi : 0 ≤ z i <;> by_cases hj : 0 ≤ z j <;> simp [hi,hj]
  have hn (i j : I) : 0 ≤ B i j := by
    by_cases hi : 0 ≤ z i <;> by_cases hj : 0 ≤ z j <;>
      simp only [B,rayEntry,rayPick,hi,hj,ite_true,ite_false] <;> exact le_max_right _ _
  have ha (i : I) : 0 ≤ a i := by
    unfold a rayPick
    split
    · exact np i
    · exact nm i
  have hz (i : I) (he : a i = 0) : |z i| = 0 := by
    rcases lt_trichotomy (z i) 0 with h|h|h
    · simp only [a,rayPick,not_le.mpr h,ite_false] at he
      exact ((zm i h).ne' he).elim
    · rw [h,abs_zero]
    simp only [a,rayPick,h.le,ite_true] at he
    exact ((zp i h).ne' he).elim
  have hrow (i : I) (hi : 0 < a i) : ∑ j, B i j * a j ≤ D i * a i := by
    by_cases h : 0 ≤ z i
    · simp only [a,D,rayPick,h,ite_true] at hi ⊢
      refine le_trans ?_ (rp i hi)
      unfold rayRow
      apply sum_le_sum
      intro j _
      by_cases hj : 0 ≤ z j
      · simp only [B,rayEntry,rayPick,h,hj,ite_true]
        exact le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (nm j))
      simp only [B,rayEntry,rayPick,h,hj,ite_true,ite_false]
      exact le_add_of_nonneg_left (mul_nonneg (le_max_right _ _) (np j))
    simp only [a,D,rayPick,h,ite_false] at hi ⊢
    refine le_trans ?_ (rm i hi)
    unfold rayRow
    apply sum_le_sum
    intro j _
    by_cases hj : 0 ≤ z j
    · simp only [B,rayEntry,rayPick,h,hj,ite_true,ite_false]
      exact le_add_of_nonneg_left (mul_nonneg (le_max_right _ _) (nm j))
    simp only [B,rayEntry,rayPick,h,hj,ite_false]
    exact le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (np j))
  have h := ray_form_le B D a (fun i => |z i|) hB hn ha hz hrow
  simp only [sq_abs] at h
  exact le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    rayEntry_bound (A i j) (z i) (z j)) h

#print axioms signed_cone_form
end Response.SATSign.Middle.NorthFinite
