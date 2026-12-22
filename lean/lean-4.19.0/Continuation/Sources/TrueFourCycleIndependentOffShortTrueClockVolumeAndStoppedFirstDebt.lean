module

public import TrueFourCycleIndependentOffShortTrueBackwardRowMajorant
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_short_true_unsigned_trunk_clock_volume
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ)
    (h S ζ : ℝ) (J : ℕ) (e : CutEdge G)
    (hh : 1≤h) (hS : 0≤S) (hζ : 0≤ζ) (hSmall : ζ*S≤1)
    (hClock : 2*S=Real.log (1+2*h))
    (hRow : ∀ f : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
      if f∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠f
      then (1:ℝ) else 0) ≤ 2*(1+ζ)) :
    (∑ k∈range J, (S^k/(k.factorial:ℝ))*
      offFreshShortPhysicalTrunkWalk G T hw h (fun _=>1) k e) ≤
      (3*Real.exp 2)*h := by
  have hh' : 0<h := by linarith
  have hW : 0≤2*(1+ζ) := by positivity
  have hMaj := off_short_true_backward_row_majorant G T hw h (2*(1+ζ)) hh' hW hRow
  calc
    _ ≤ ∑ k∈range J, (S*(2*(1+ζ)))^k/(k.factorial:ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [mul_pow, show S^k*(2*(1+ζ))^k/(k.factorial:ℝ) =
        (S^k/(k.factorial:ℝ))*(2*(1+ζ))^k by ring]
      exact mul_le_mul_of_nonneg_left (hMaj k e) (by positivity)
    _ ≤ Real.exp (S*(2*(1+ζ))) := Real.sum_le_exp_of_nonneg (by positivity) _
    _ = (1+2*h)*Real.exp (2*(ζ*S)) := by
      rw [show S*(2*(1+ζ))=2*S+2*(ζ*S) by ring,Real.exp_add,hClock,
        Real.exp_log (by linarith)]
    _ ≤ (3*Real.exp 2)*h := by
      calc
        _ ≤ (3*h)*Real.exp 2 := mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_nonneg _) (by positivity)
        _ = _ := by ring

/-- Combine the physical clock majorant with the per-pivot stopped
local count. hPrice is the regrouped *unsigned* calibration debt
from the actual weighted enumeration, not a signed cancellation. -/
theorem off_short_stopped_first_h_eta_debt
    (N i : ℕ) (good : ℕ→Graph→Prop)
    (F localCount : Graph→ℝ) (h η C : ℝ) (hh : 0≤h) (hη : 0≤η)
    (hPrice : ∀ G,good i G→F G≤((3*Real.exp 2)*h*η)*localCount G)
    (hLocal : guardedHostMean (physicalCompleteOffers N) good localCount i 0
      (physicalCompleteGraph N)≤C*((N:ℝ)*h)) :
    guardedHostMean (physicalCompleteOffers N) good F i 0 (physicalCompleteGraph N)≤
      ((3*Real.exp 2)*C*((N:ℝ)*h))*(h*η) := by
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    good F (fun G=>((3*Real.exp 2)*h*η)*localCount G) 0 i (physicalCompleteGraph N)
    (fun G hg=>hPrice G (by simpa using hg))).trans ?_
  rw [guardedHostMean_mul]
  exact (mul_le_mul_of_nonneg_left hLocal (by positivity)).trans_eq (by ring)

end
end JSP960.TrueFourCycle
