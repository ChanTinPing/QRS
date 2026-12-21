module

public import BookPrivateCavityBFLForwardPhysicalGate
@[expose] public section

namespace JSP960.BookPrivateCavity
open scoped BigOperators

section
variable {R : Type*} [Fintype R] [DecidableEq R]
variable (adj : R → R → Prop) [DecidableRel adj]

theorem closedWalkCone_symm_of_operator (A : EucOp R) (hA : cavitySymmetric A)
    {q : ℝ} (hq : q ≠ 0)
    (hEntry : ∀ i j, A (EuclideanSpace.single j 1) i = if adj i j then q else 0)
    (k : ℕ) (u v : R) :
    closedWalkCone adj k u v = closedWalkCone adj k v u := by
  have h := cavitySymmetric_pow hA k (EuclideanSpace.single u 1) (EuclideanSpace.single v 1)
  rw [← real_inner_comm ((A^k) (EuclideanSpace.single u 1)) (EuclideanSpace.single v 1)] at h
  simp only [EuclideanSpace.inner_single_left,RCLike.conj_to_real,one_mul,
    eucPow_walk adj A q hEntry] at h
  exact_mod_cast (mul_left_cancel₀ (pow_ne_zero _ hq) h)

theorem simple_gate_pin_card (A : EucOp R) (hA : cavitySymmetric A)
    {q : ℝ} (hq : q ≠ 0)
    (hEntry : ∀ i j, A (EuclideanSpace.single j 1) i = if adj i j then q else 0)
    (l r : ℕ) (x : R) (L U : Finset R) :
    Fintype.card (Σ u : L, Σ v : U,
      {w : walkPinnedAt adj l r u.1 x v.1 // Function.Injective w.1.1}) ≤
      (∑ u∈L,closedWalkCone adj l x u)*(∑ v∈U,closedWalkCone adj r x v) := by
  classical
  simp only [Fintype.card_sigma]
  have h (u : L) (v : U) :
      Fintype.card {w : walkPinnedAt adj l r u.1 x v.1 // Function.Injective w.1.1} ≤
      closedWalkCone adj l x u.1 * closedWalkCone adj r x v.1 := by
    have h := pinned_simple_walk_card adj l r u.1 x v.1
    rw [walkTuple_card,walkTuple_card,closedWalkCone_symm_of_operator adj A hA hq hEntry l u.1 x] at h
    exact h
  calc
    _ ≤ ∑ u : L, ∑ v : U, closedWalkCone adj l x u.1 * closedWalkCone adj r x v.1 :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h u v
    _ = _ := by
      rw [← Finset.sum_coe_sort L,← Finset.sum_coe_sort U,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]

/-- A single mixed long leg is enough; the other can be paid at
its crude maximum-degree rate, regardless of short-scale dependence. -/
theorem simple_gate_pin_one_mixed_leg (A : EucOp R) (hA : cavitySymmetric A)
    (u : EuclideanSpace ℝ R) (hu : ‖u‖=1) {ell beta D p b : ℝ}
    (hD : 0 < D) (huA : A u = ell • u)
    (hB : ‖A-ell•averageProjection u‖≤beta)
    (hEntry : ∀ i j, A (EuclideanSpace.single j 1) i =
      if adj i j then D⁻¹ else 0)
    (Delta l r : ℕ) (x : R) (L U : Finset R)
    (hrow : ∀ i, (Finset.univ.filter (adj i)).card ≤ Delta)
    (hell : 0 ≤ ell^(r+1))
    (hψ : ∀ i, |u i| ≤ b) (hMode : ell^(r+1)*b^2*(U.card:ℝ) ≤ p)
    (hNoise : beta^(r+1)*Real.sqrt U.card ≤ p) :
    (Fintype.card (Σ a : L, Σ v : U,
      {w : walkPinnedAt adj l (r+1) a.1 x v.1 // Function.Injective w.1.1}):ℝ) ≤
      (Delta:ℝ)^l*(2*p*D^(r+1)) := by
  classical
  have hCount := simple_gate_pin_card adj A hA (inv_ne_zero hD.ne') hEntry l (r+1) x L U
  have hL := gate_walk_count_le_row_power adj L Delta hrow l x
  have hb : 0 ≤ b := (abs_nonneg (u x)).trans (hψ x)
  have hG : |∑ j∈U,u j| ≤ (U.card:ℝ)*b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ U,b := Finset.sum_le_sum (fun i _ => hψ i)
      _ = _ := by simp [nsmul_eq_mul]
  have hLeading : ell^(r+1)*u x*(∑ j∈U,u j) ≤ p := by
    have hNu := le_abs_self (u x*(∑ j∈U,u j))
    rw [abs_mul] at hNu
    have hNum := hNu.trans (mul_le_mul (hψ x) hG (abs_nonneg _) hb)
    have h := mul_le_mul_of_nonneg_left hNum hell
    calc
      _ ≤ ell^(r+1)*(b*((U.card:ℝ)*b)) := by simpa only [mul_assoc] using h
      _ = ell^(r+1)*b^2*(U.card:ℝ) := by ring
      _ ≤ p := hMode
  have hGates := gate_to_pin_normalized_entry adj A hA u hu huA hB hEntry U x r
  have hScale : (D⁻¹)^(r+1)*(∑ j∈U,(closedWalkCone adj (r+1) x j:ℝ)) ≤ 2*p := by
    have h := (abs_le.mp hGates).2
    linarith only [h,hLeading,hNoise]
  have hU : (∑ j∈U,(closedWalkCone adj (r+1) x j:ℝ)) ≤ 2*p*D^(r+1) := by
    rw [inv_pow,mul_comm,← div_eq_mul_inv] at hScale
    exact (div_le_iff₀ (pow_pos hD _)).mp hScale
  have hCount' : (Fintype.card (Σ a : L, Σ v : U,
        {w : walkPinnedAt adj l (r+1) a.1 x v.1 // Function.Injective w.1.1}):ℝ) ≤
      (∑ a∈L,(closedWalkCone adj l x a:ℝ))*(∑ v∈U,(closedWalkCone adj (r+1) x v:ℝ)) := by
    exact_mod_cast hCount
  exact hCount'.trans (mul_le_mul (by exact_mod_cast hL) hU (by positivity) (by positivity))

end
end JSP960.BookPrivateCavity


