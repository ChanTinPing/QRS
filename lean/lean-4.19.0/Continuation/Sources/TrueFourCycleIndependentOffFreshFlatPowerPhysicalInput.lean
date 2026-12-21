module

public import TrueFourCycleIndependentOffFreshFlatPowerRelative
public import TrueFourCycleEffectiveSignedTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle
open scoped BigOperators Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The genuine live-codegree relative row error supplies the
one-step column error by physical-link symmetry. Iterate that small
column sum without replacing it by the spectral bound. -/
theorem off_fresh_residual_column_power
    (E : Matrix I I ℝ) (L δ : ℝ) (hL : 0≤L)
    (hCol : ∀ w, columnAbs E w≤L) (hSmall : ∀ w, |∑ z,E z w|≤δ) :
    ∀ k w, |∑ z,(E^(k+1)) z w|≤δ*L^k := by
  intro k
  induction k with
  | zero => intro w; simpa using hSmall w
  | succ k ih =>
    intro w
    have hEq : (∑ z,(E^(k+1+1)) z w) = ∑ y,(∑ z,(E^(k+1)) z y)*E y w := by
      rw [pow_succ]
      simp_rw [Matrix.mul_apply,sum_mul]
      exact sum_comm
    have hδ : 0≤δ := (abs_nonneg _).trans (hSmall w)
    rw [hEq]
    calc
      _ ≤ ∑ y,|(∑ z,(E^(k+1)) z y)*E y w| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ y,(δ*L^k)*|E y w| := by
        apply sum_le_sum
        intro y _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ih y) (abs_nonneg _)
      _ = (δ*L^k)*columnAbs E w := by rw [columnAbs,mul_sum]
      _ ≤ _ := by
        rw [pow_succ,←mul_assoc]
        exact mul_le_mul_of_nonneg_left (hCol w) (by positivity)

theorem off_fresh_residual_fixed_power
    (E : Matrix I I ℝ) (q : ℝ) (hq : 0≤q)
    (hSpec : ∀ x,vectorTwoNorm (E *ᵥ x)≤q*vectorTwoNorm x)
    (k : ℕ) (v w : I) :
    |(E^k) v w|≤q^k := by
  have h := contracted_residual_product_entry (fun _ : Unit=>E) hq
    (fun _ x=>hSpec x) (List.replicate k ()) v w
  simpa [List.map_replicate,List.prod_replicate] using h

/-- The physical input can now be kept as one-step column smallness,
the selected fixed-link Euclidean norm, and true finite row sums.
These are distinct inputs with distinct scales. -/
theorem off_fresh_fixed_link_relative_from_residual
    (B E : Matrix I I ℝ) (hB : B=flatLinkMatrix+E) (k : ℕ) (v w : I)
    (δrow δfixed R L q : ℝ) (hR : 0≤R) (hL : 1≤L) (hq : 0≤q)
    (hRow : |(∑ z,(B^k) v z)-1|≤δfixed)
    (hRows : ∀ j<k, |∑ z,(B^j) v z|≤R)
    (hCol : ∀ y, columnAbs E y≤L) (hSmall : ∀ y, |∑ z,E z y|≤δrow)
    (hSpec : ∀ x,vectorTwoNorm (E *ᵥ x)≤q*vectorTwoNorm x) :
    |(B^(k+1)) v w-(Fintype.card I:ℝ)⁻¹|≤
      q^(k+1)+(Fintype.card I:ℝ)⁻¹*(δfixed+(k:ℝ)*R*(δrow*L^k)) := by
  have hδ : 0≤δrow := (abs_nonneg _).trans (hSmall w)
  apply off_fresh_fixed_link_relative B E hB k v w δfixed R (δrow*L^k)
    (q^(k+1)) hR hRow hRows _
    (off_fresh_residual_fixed_power E q hq hSpec (k+1) v w)
  intro j hj hj0
  have H := off_fresh_residual_column_power E L δrow (by linarith) hCol hSmall (j-1) w
  rw [Nat.sub_add_cancel hj0] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hL (by omega : j-1≤k)) hδ)

#print axioms off_fresh_fixed_link_relative_from_residual
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
