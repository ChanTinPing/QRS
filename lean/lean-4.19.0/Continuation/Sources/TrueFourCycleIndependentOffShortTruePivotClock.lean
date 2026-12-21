module

public import TrueFourCycleIndependentOffShortTrueIncidenceColumn
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem off_short_true_incidence_row_as_walk
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ) (h : ℝ) :
    ∀ k e, (∑ f : CutEdge G,((offShortTrueIncidenceMatrix G T hw h)^k) e f) =
      offFreshShortPhysicalTrunkWalk G T hw h (fun _=>1) k e := by
  intro k
  induction k with
  | zero => intro e; simp [Matrix.one_apply,offFreshShortPhysicalTrunkWalk]
  | succ k ih =>
    intro e
    let B := offShortTrueIncidenceMatrix G T hw h
    change (∑ f : CutEdge G,(B^(k+1)) e f) = _
    simp only [pow_succ',Matrix.mul_apply]
    rw [Finset.sum_comm]
    have ihB (j : CutEdge G) : (∑ f : CutEdge G,(B^k) j f) =
        offFreshShortPhysicalTrunkWalk G T hw h (fun _=>1) k j := ih j
    simp only [←Finset.mul_sum,ihB]
    unfold B offShortTrueIncidenceMatrix
    simp only [offFreshShortPhysicalTrunkWalk]
    simp only [mul_assoc,←Finset.mul_sum]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp

/-- Sum the original-root leading coefficients at one port first,
then charge the exact matched pivot column to the actual unsigned
clock volume. The physical same-pivot reversal supplies the equality. -/
theorem off_short_compatible_true_pivot_clock
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ)
    (h S ζ : ℝ) (J : ℕ) (f : CutEdge G)
    (hh : 1≤h) (hS : 0≤S) (hζ : 0≤ζ) (hSmall : ζ*S≤1)
    (hClock : 2*S=Real.log (1+2*h))
    (hRow : ∀ e : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
      if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
      then (1:ℝ) else 0) ≤ 2*(1+ζ)) :
    (∑ k∈range J, (S^k/(k.factorial:ℝ))*
      (∑ e : CutEdge G,((offShortTrueIncidenceMatrix G T hw h)^k) e f))≤
      (3*Real.exp 2)*h := by
  simp_rw [off_short_true_incidence_power_fixed_pivot G T hw h _ f,
    off_short_true_incidence_row_as_walk]
  exact off_short_true_unsigned_trunk_clock_volume G T hw h S ζ J f hh hS hζ hSmall hClock hRow

end
end JSP960.TrueFourCycle
