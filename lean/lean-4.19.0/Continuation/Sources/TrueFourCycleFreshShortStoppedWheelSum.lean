module

public import TrueFourCycleFreshShortBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

/-- Weighted stopped enumeration: each actual eligible fresh tip is charged
inside its local wheel cell. No probabilistic independence is used. -/
theorem off_fresh_short_stopped_wheel_tip_payment
    {W R : Type*} (W₀ : Finset W) (R₀ : Finset R)
    (weight : W → ℝ) (wheel tip : W → R → ℝ)
    {h P V : ℝ}
    (hh : 0<h) (hP : 0≤P)
    (hw : ∀ w∈W₀, 0≤weight w)
    (ht : ∀ w∈W₀, ∀ r∈R₀, |tip w r|≤P*h*wheel w r)
    (hV : (∑ w∈W₀, weight w*(∑ r∈R₀, wheel w r))≤V) :
    (∑ w∈W₀, weight w*(∑ r∈R₀, |tip w r|))≤P*h*V := by
  calc
    _ ≤ ∑ w∈W₀, weight w*(∑ r∈R₀, P*h*wheel w r) := by
      apply Finset.sum_le_sum
      intro w hW
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (ht w hW)) (hw w hW)
    _ = P*h*(∑ w∈W₀, weight w*(∑ r∈R₀, wheel w r)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hV (mul_nonneg hP hh.le)

/-- Leading rooted templates cost n*h^m before tip choice, and precisely
h^m is removed by normalization. Use m+1 in the nonempty-trunk chart. -/
theorem off_fresh_short_normalized_wheel_payment
    (n h P C Z : ℝ) (m : ℕ)
    (hh : 0<h)
    (hZ : Z≤P*h*(C*n*h^m)) :
    Z/h^m≤P*C*n*h := by
  apply (div_le_iff₀ (pow_pos hh m)).2
  calc
    Z ≤ P*h*(C*n*h^m) := hZ
    _ = P*C*n*h*h^m := by ring

end
end JSP960.TrueFourCycle
