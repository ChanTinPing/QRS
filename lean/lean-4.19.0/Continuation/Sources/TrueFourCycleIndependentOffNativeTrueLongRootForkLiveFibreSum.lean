module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkOrientedHostMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_long_root_oriented_fibre_empty_of_not_live
    (N l r : ℕ) (G : Graph) (x s : ℕ) (h : edge x s∉G.toFinset) :
    offLongRootOrientedFibre N l r G x s=∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro q hq
  exact h (off_long_root_oriented_fibre_needs_live N l r G q x s hq)

theorem off_long_root_wheel_live_direction_sum
    (N l r : ℕ) (G : Graph) (grad : Edge→ℝ) :
    (∑ q∈offLongRootWheelRoster N l r G,grad (offLongRootWheelEdge N l r q)) =
      ∑ xs∈offLongRootLiveDirections N G,
        grad (edge xs.1 xs.2)*(offLongRootOrientedFibre N l r G xs.1 xs.2).card := by
  rw [off_long_root_wheel_oriented_sum]
  unfold offLongRootLiveDirections
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro xs _
  by_cases h : edge xs.1 xs.2∈G.toFinset
  · simp [h]
  · simp [h,off_long_root_oriented_fibre_empty_of_not_live N l r G xs.1 xs.2 h]

theorem off_long_root_wheel_live_direction_card_eq
    (N l r : ℕ) (G : Graph) :
    ((offLongRootWheelRoster N l r G).card:ℝ) =
      ∑ xs∈offLongRootLiveDirections N G,
        ((offLongRootOrientedFibre N l r G xs.1 xs.2).card:ℝ) := by
  simpa using off_long_root_wheel_live_direction_sum N l r G (fun _=>(1:ℝ))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
