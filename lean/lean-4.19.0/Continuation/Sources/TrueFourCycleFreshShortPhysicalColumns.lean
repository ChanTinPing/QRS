module

public import TrueFourCycleFreshShortSymmetricLimit
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants NormedSpace
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem off_fresh_short_actual_exp_column
    (g : Graph) (os : Finset Offer) (hw : ∀ a∈os, Eligible g a) (D t P : ℝ)
    (hNorm : ‖exp ℝ ((-t) • physicalTransition g os hw D)‖ ≤ P) (e : CutEdge g) :
    columnAbs (fun i j =>
      (exp ℝ ((-t) • physicalTransition g os hw D)) (Pi.single j 1) i) e ≤ P := by
  let B := (-t) • physicalTransition g os hw D
  apply off_fresh_short_column_from_clm (exp ℝ B) P hNorm _ e
  apply off_fresh_short_clm_exp_symmetric B
  intro i j
  change ((-t) • physicalTransition g os hw D) (Pi.single j 1) i =
    ((-t) • physicalTransition g os hw D) (Pi.single i 1) j
  simp only [ContinuousLinearMap.smul_apply,Pi.smul_apply,
    off_fresh_short_physical_basis_symmetric g os hw D i j]

end
end JSP960.TrueFourCycle
