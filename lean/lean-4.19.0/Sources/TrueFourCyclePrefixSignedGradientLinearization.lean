module

public import TrueFourCyclePrefixSignedGradientPairing
public import TerminalDegreeLateEnergyThinSameMC4Motifs
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem signed_c4_one_slot_gradient (W Δ : V→V→ℝ) (hΔ : ∀ a, Δ a a=0) :
    c4Quad (fun a b c d=>Δ a b*W b c*W c d*W d a) =
      ∑ a, ∑ b, Δ a b*signedGradient W b a := by
  unfold c4Quad
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases hab : a=b
  · subst b
    simp [hΔ,distinctCycle]
  unfold signedGradient
  simp only [mul_sum]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  have H : distinctCycle a b c d ↔
      c ≠ b ∧ c ≠ a ∧ d ≠ b ∧ d ≠ a ∧ c ≠ d := by
    simp only [distinctCycle,ne_comm]
    tauto
  by_cases h : distinctCycle a b c d
  · simp only [ite_eq_left h,ite_eq_left (H.mp h)]
    ring
  · simp only [ite_eq_right h,ite_eq_right (fun h'=>h (H.mpr h')),mul_zero]

/-- Exact first variation of the ordered cycle polynomial divided by eight.
The half over ordered edges converts the four cyclic slots. -/
theorem signed_c4_first_variation (W Δ : V→V→ℝ) (hΔ : ∀ a, Δ a a=0) :
    c4Quad (fun a b c d=>
       Δ a b*W b c*W c d*W d a + Δ b c*W c d*W d a*W a b +
       Δ c d*W d a*W a b*W b c + Δ d a*W a b*W b c*W c d)/8 =
      (∑ a, ∑ b, Δ a b*signedGradient W b a)/2 := by
  let f := fun (a b c d : V)=>Δ a b*W b c*W c d*W d a
  change c4Quad (fun a b c d=>f a b c d+f b c d a+f c d a b+f d a b c)/8 = _
  simp only [c4Quad_add]
  rw [c4Quad_rotate (fun a b c d=>f c d a b),c4Quad_rotate (fun a b c d=>f b c d a),
    c4Quad_rotate f]
  rw [←signed_c4_one_slot_gradient W Δ hΔ]
  change (c4Quad f+c4Quad f+c4Quad f+c4Quad f)/8=c4Quad f/2
  ring

#print axioms signed_c4_first_variation
end
end JSP960.TrueFourCycle
