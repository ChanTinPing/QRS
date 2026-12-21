module

public import TrueFourCycleIndependentOffShortDecoratedTrunkEquiv
public import TrueFourCycleFreshShortPhysicalTrunkWalk
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

/-- When no condition on the backward history is imposed, the endpoint
sum is an iterated sum over the actual face and exiting edge.  In
particular parallel occurrences with the same exiting edge persist. -/
def offShortDecoratedTrunkNumerator (G : Graph) (T : Finset Offer)
    (hw : ∀ τ∈T,Eligible G τ) (f : CutEdge G→ℝ) :
    ℕ → CutEdge G → ℝ
  | 0,e => f e
  | k+1,e => ∑ τ : CutFace T,∑ j : CutEdge G,
      if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e then
        offShortDecoratedTrunkNumerator G T hw f k j else 0

theorem off_short_decorated_trunk_normalized (G : Graph) (T : Finset Offer)
    (hw : ∀ τ∈T,Eligible G τ) (h : ℝ) (f : CutEdge G→ℝ) (k : ℕ) (e : CutEdge G) :
    h⁻¹^k * offShortDecoratedTrunkNumerator G T hw f k e =
      ((physicalTransition G T hw h)^k) f e := by
  rw [←off_fresh_actual_short_trunk_walk_is_power]
  induction k generalizing e with
  | zero => simp [offShortDecoratedTrunkNumerator,offFreshShortPhysicalTrunkWalk]
  | succ k ih =>
    simp only [offShortDecoratedTrunkNumerator,offFreshShortPhysicalTrunkWalk,
      pow_succ',mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all only [mul_zero]

/-- A single fixed terminal pivot, as needed by the local-port
decomposition. The operator does not count merely the exposed edges. -/
theorem off_short_decorated_trunk_fixed_pivot (G : Graph) (T : Finset Offer)
    (hw : ∀ τ∈T,Eligible G τ) (h : ℝ) (k : ℕ) (e f : CutEdge G) :
    h⁻¹^k * offShortDecoratedTrunkNumerator G T hw (Pi.single f 1) k e =
      ((physicalTransition G T hw h)^k) (Pi.single f 1) e :=
  off_short_decorated_trunk_normalized G T hw h _ k e

end
end JSP960.TrueFourCycle
