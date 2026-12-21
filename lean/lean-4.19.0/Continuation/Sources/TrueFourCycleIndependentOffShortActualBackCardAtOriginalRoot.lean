module

public import TrueFourCycleIndependentOffShortCompatibleActualBackRosterMembership
@[expose] public section
namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem off_short_actual_operator_as_incidence_power
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ) (h : ℝ)
    (f : CutEdge G) :
    ∀ k e,((physicalTransition G T hw h)^k) (Pi.single f 1) e =
      ((offShortTrueIncidenceMatrix G T hw h)^k) e f := by
  intro k
  induction k with
  | zero =>
    intro e
    simp [Matrix.one_apply,Pi.single_apply,eq_comm]
  | succ k ih =>
    intro e
    rw [←off_fresh_actual_short_trunk_walk_is_power]
    simp only [offFreshShortPhysicalTrunkWalk,off_fresh_actual_short_trunk_walk_is_power,ih]
    rw [pow_succ',Matrix.mul_apply]
    unfold offShortTrueIncidenceMatrix
    simp only [mul_assoc,←Finset.mul_sum]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp

theorem off_short_true_back_to_root_card_at_original_root
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (h : ℝ) (e : CutEdge G) (s : OffFreshBackwardState G) (k : ℕ) :
    h⁻¹^k*((offShortTrueBackToRoot hw e k s).card:ℝ) =
      ((physicalTransition G T hw h)^k) (Pi.single s.1 1) e := by
  rw [off_short_true_back_to_root_card_eq_power]
  simp only [off_short_actual_operator_as_incidence_power]
  have hs : Matrix.transpose ((offShortTrueIncidenceMatrix G T hw h)^k) =
      (offShortTrueIncidenceMatrix G T hw h)^k := by
    rw [Matrix.transpose_pow,off_short_true_incidence_symmetric]
  exact congrArg (fun M : Matrix (CutEdge G) (CutEdge G) ℝ=>M e s.1) hs

end
end JSP960.TrueFourCycle