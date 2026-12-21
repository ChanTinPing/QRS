module

public import RegularHardRing
@[expose] public section

/-! The forbidden contribution is bounded by the unrestricted trace.
The allowed contribution is strictly positive in every length ≥ 3. -/
open Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

namespace Marked

variable {k u : ℕ} {p : ℝ} (g : FixedInput (Fin k) (u+1) p)

include g in
theorem residual_bounds (hk : 3 ≤ k) (hu : 2*k ≤ u) (i : ℕ) :
    (0 ≤ residualValue k u p i ∧
      residualValue k u p i ≤ Matrix.trace ((Slot.step (Fin k) (u+1) p)^(i+1))) ∧
    (2 ≤ i → residualValue k u p i < Matrix.trace ((Slot.step (Fin k) (u+1) p)^(i+1))) := by
  let a (_ : Fin (i+1)) : Fin (u+2) := 1
  let b (_ : Fin (i+1)) : Fin (u+2) := 0
  let q (y : Fin (i+1) → Star k (u+2)) := ∏ j, starLaw p (y j)
  let t (y : Fin (i+1) → Star k (u+2)) :=
    if linked y then ringProduct p k a b y else 0
  let S := ((u+2:ℕ):ℝ)^(i+1)
  have hs : 0 < S := by unfold S; positivity
  have pos (y) : 0 ≤ q y := prod_nonneg fun _ _ => star_nonneg g _
  have rp (y) : 0 ≤ ringProduct p k a b y := prod_nonneg fun _ _ => kernel_nonneg g _ _ _ _
  have ht : Matrix.trace ((Slot.step (Fin k) (u+1) p)^(i+1)) =
      S * ∑ y, q y * ringProduct p k a b y := by
    have e := ring_expectation (k:=k) p i a b (fun _ => one_ne_zero)
    exact ((eq_div_iff hs.ne').mp e).symm.trans (mul_comm _ _)
  rw [ht]
  by_cases h : i < 2
  · rw [residualValue,ite_eq_left h]
    exact ⟨⟨le_rfl,mul_nonneg hs.le (sum_nonneg fun y _ => mul_nonneg (pos y) (rp y))⟩,
      fun h' => (h.not_ge h').elim⟩
  have e : residualValue k u p i = S * ∑ y, q y * t y := by
    rw [residualValue,ite_eq_right h]
    rfl
  rw [e]
  have lt : (∑ y, q y * t y) < ∑ y, q y * ringProduct p k a b y := by
    apply sum_lt_sum
    · intro y _
      refine mul_le_mul_of_nonneg_left ?_ (pos y)
      unfold t
      split
      · exact le_rfl
      exact rp y
    · obtain ⟨y,hny,hy⟩ := hard_ring hk (show 2 < i+1 by omega) hu g
      refine ⟨y,mem_univ _,?_⟩
      rw [show t y = 0 from ite_eq_right hny,mul_zero]
      exact hy
  have hlt := mul_lt_mul_of_pos_left lt hs
  refine ⟨⟨mul_nonneg hs.le (sum_nonneg fun y _ => mul_nonneg (pos y) ?_),hlt.le⟩,fun _ => hlt⟩
  unfold t
  split
  · exact rp _
  exact le_rfl

#print axioms residual_bounds
end Marked
end Response.Regular.PairingLimit
