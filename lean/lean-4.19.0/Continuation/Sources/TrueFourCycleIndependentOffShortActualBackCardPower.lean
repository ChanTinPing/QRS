module

public import TrueFourCycleIndependentOffShortTrueBackToRootRoster
public import TrueFourCycleIndependentOffShortDecoratedTrunkPower
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Concrete relaxed word cardinal agrees with the iterated physical
incidence sum, now at one prescribed original root. -/
theorem off_short_true_back_to_root_card_eq_numerator
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (e : CutEdge G) :
    ∀ k (s : OffFreshBackwardState G),
    ((offShortTrueBackToRoot hw e k s).card:ℝ) =
      offShortDecoratedTrunkNumerator G T hw (Pi.single e 1) k s.1 := by
  intro k
  induction k with
  | zero =>
    intro s
    by_cases hs : s.1=e
    · simp [offShortTrueBackToRoot,offShortDecoratedTrunkNumerator,Pi.single_apply,hs]
    · simp [offShortTrueBackToRoot,offShortDecoratedTrunkNumerator,Pi.single_apply,hs]
  | succ k ih =>
    intro s
    rw [off_short_true_back_to_root_card_succ,Nat.cast_sum]
    simp_rw [ih]
    let F := offShortDecoratedTrunkNumerator G T hw (Pi.single e 1) k
    change (∑ m∈(offFreshShortBackwardIncident G T hw s.1).sigma
      (fun τ=>(physicalFace G T hw τ).erase s.1),F m.2) =
        ∑ τ : CutFace T,∑ j : CutEdge G,
          if s.1∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠s.1
          then F j else 0
    rw [Finset.sum_sigma]
    have hOut : offFreshShortBackwardIncident G T hw s.1 =
        Finset.univ.filter (fun τ : CutFace T=>s.1∈physicalFace G T hw τ) := by
      ext τ
      simp [offFreshShortBackwardIncident]
    rw [hOut,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro τ _
    by_cases h : s.1∈physicalFace G T hw τ
    · have hIn : (physicalFace G T hw τ).erase s.1 =
          Finset.univ.filter (fun j : CutEdge G=>j∈physicalFace G T hw τ ∧ j≠s.1) := by
        ext j
        simp [and_comm]
      rw [if_pos h,hIn,Finset.sum_filter]
      simp only [h,true_and]
    · simp [h]

theorem off_short_true_back_to_root_card_eq_power
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (h : ℝ) (e : CutEdge G) (s : OffFreshBackwardState G) (k : ℕ) :
    h⁻¹^k*((offShortTrueBackToRoot hw e k s).card:ℝ) =
      ((physicalTransition G T hw h)^k) (Pi.single e 1) s.1 := by
  rw [off_short_true_back_to_root_card_eq_numerator]
  exact off_short_decorated_trunk_fixed_pivot G T hw h k s.1 e

end
end JSP960.TrueFourCycle