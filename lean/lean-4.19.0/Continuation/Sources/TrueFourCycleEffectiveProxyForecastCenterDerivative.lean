module

public import TrueFourCyclePrefixSignedGradientCentered
public import BookPrivateCavitySameMC4Expansion
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set
open JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Derivative of the unchanged distinct-label cycle observable when
only its common center moves. The factor 1/2 is for unoriented C4. -/
theorem effective_proxy_centered_cycle_derivative (Q : V → V → ℝ) (z : ℝ) :
    HasDerivAt (fun t => signedC4 (signedCenter Q t))
      (-(1/2:ℝ)*cycleFold (markPath (signedCenter Q z))) z := by
  let B := signedCenter Q z
  let P := markPath B
  have ht (u v : V) (huv : u≠v) :
      HasDerivAt (fun t => signedCenter Q t u v) (-1) z := by
    simpa [signedCenter,huv,Pi.sub_def] using (hasDerivAt_const z (Q u v)).sub (hasDerivAt_id z)
  have h (a b c d : V) :
      HasDerivAt (fun t => if distinctCycle a b c d then
        cycleWeight (signedCenter Q t) a b c d else 0)
      (if distinctCycle a b c d then -rots4 P a b c d else 0) z := by
    by_cases hc : distinctCycle a b c d
    · simp only [ite_eq_left hc]
      obtain ⟨hab,_,had,hbc,_,hcd⟩ := hc
      convert (((ht a b hab).mul (ht b c hbc)).mul (ht c d hcd)).mul (ht d a had.symm)
        using 1
      · funext t
        rfl
      · unfold P B rots4 rotateF markPath
        simp only [Pi.mul_apply]
        ring
    · simpa only [ite_eq_right hc] using (hasDerivAt_const z (0:ℝ))
  have H : HasDerivAt (fun t => cycleFold (cycleWeight (signedCenter Q t)))
      (cycleFold (fun a b c d => -rots4 P a b c d)) z :=
    HasDerivAt.fun_sum (fun a _ => HasDerivAt.fun_sum (fun b _ =>
      HasDerivAt.fun_sum (fun c _ => HasDerivAt.fun_sum (fun d _ => h a b c d))))
  have hR : cycleFold (fun a b c d => -rots4 P a b c d) = -4*cycleFold P := by
    calc
      _ = cycleFold (fun a b c d => (-1:ℝ)*rots4 P a b c d) := by simp only [neg_one_mul]
      _ = _ := by rw [cycleFold_mul,cycleFold_rots4_def]; ring
  have hH := H.div_const 8
  rw [hR] at hH
  convert hH using 1
  · rfl
  · change -(1/2:ℝ)*cycleFold P = -4*cycleFold P/8
    ring

end
end JSP960.TrueFourCycle
