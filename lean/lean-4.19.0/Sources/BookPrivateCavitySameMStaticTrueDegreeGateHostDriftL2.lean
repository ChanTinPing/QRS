module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostSectorMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology
noncomputable section

/-- The signed pointwise resource estimate is used only for one factor;
    the second factor is the sharp stopped L¹ inventory rather than
    the uniform maximum repeated over all resources. -/
theorem degree_gate_signed_and_absolute_guarded_L2 (T : Finset Offer) (good : ℕ→Graph→Prop)
    (i : ℕ) (G₀ : Graph) (F : Graph→Edge→ℝ) (X : Graph→Finset Edge)
    (P Q : ℝ)
    (hSigned : ∀ G,good i G→∀ e∈X G,|F G e|≤P)
    (hAbsolute : guardedHostMean T good (fun G=>∑ e∈X G,|F G e|) i 0 G₀≤Q)
    (hP : 0≤P) :
    guardedHostMean T good (fun G=>∑ e∈X G,(F G e)^2) i 0 G₀≤P*Q := by
  refine (degree_gate_guarded_mean_mono_terminal T good
    (fun G=>∑ e∈X G,(F G e)^2) (fun G=>P*(∑ e∈X G,|F G e|)) i 0 G₀ (fun G hG=>?_)).trans ?_
  · dsimp only
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    have H := mul_le_mul_of_nonneg_right (hSigned G (by simpa using hG) e he) (abs_nonneg (F G e))
    rw [←pow_two,sq_abs] at H
    exact H
  · rw [guardedHostMean_mul]
    exact mul_le_mul_of_nonneg_left hAbsolute hP

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
