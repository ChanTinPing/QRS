module

public import BookPrivateCavitySameMStaticObservedBlockMoment
public import BookPrivateCavitySameMStaticPhysicalRatio
public import Mathlib.Data.Nat.Choose.Cast
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM

open scoped BigOperators

private theorem four_cycle_count (n : ℕ) :
    (n : ℝ) * (n - 1) * (n - 2) * (n - 3) / 8 = 3 * (n.choose 4 : ℝ) := by
  by_cases hn : 3 ≤ n
  · have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose n 4)
    simp only [show 4 = 3 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_one,
      Nat.cast_mul, Nat.cast_sub hn, Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_ofNat] at h
    norm_num [Nat.factorial] at h
    linarith only [h]
  · interval_cases n <;> norm_num [Nat.choose]

/-- The full-graph statistic uses the observed number of edges divided by
the number of possible edges. The numerator counts ordered simple cycles
and divides by eight, accounting for the starting vertex and direction. -/
theorem physicalCenteredC4Ratio_eq_manuscript
    {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (G : StaticParityGraphType V k) :
    let n := Fintype.card (V ⊕ Bool)
    let q := ((staticGraphEdgeCount G).val : ℝ) / (n.choose 2 : ℝ)
    let A := fun u v => (if G.val u v then (1 : ℝ) else 0) - q
    physicalCenteredC4Ratio G.val =
      ((∑ a, ∑ b, ∑ c, ∑ d,
        if distinctCycle a b c d then A a b * A b c * A c d * A d a else 0) / 8) /
        (3 * (n.choose 4 : ℝ) * q ^ 5) := by
  classical
  intro n q A
  have hDensity : observedDensity G.val = q := by
    rw [static_observedDensity_from_edge_count]
    change (2 * ((staticGraphEdgeCount G).val : ℝ)) / ((n : ℝ) * (n - 1)) = _
    simp only [q, Nat.cast_choose_two, div_div_eq_mul_div, mul_comm]
  have hCapacity : centeredC4Capacity G.val = 3 * (n.choose 4 : ℝ) * q ^ 5 := by
    unfold centeredC4Capacity
    dsimp only
    rw [hDensity, ← four_cycle_count]
    ring
  unfold physicalCenteredC4Ratio
  rw [hCapacity, hDensity]
  congr 1
  unfold signedC4
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases h : distinctCycle a b c d
  · have ⟨hab, _, had, hbc, _, hcd⟩ := h
    simp [h, cycleWeight, centeredAdjacency, A, hab, had.symm, hbc, hcd]
  · simp [h]

#print axioms physicalCenteredC4Ratio_eq_manuscript

end JSP960.BookPrivateCavity.SameM
