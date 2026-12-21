module

public import TrueFourCycleFreshShortSymmetricPowers
public import BookPrivateCavityLinkWalk
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem off_fresh_short_physical_basis_symmetric
    (g : Graph) (os : Finset Offer) (hw : ∀ a∈os, Eligible g a) (D : ℝ)
    (e f : CutEdge g) :
    physicalTransition g os hw D (Pi.single f 1) e =
    physicalTransition g os hw D (Pi.single e 1) f := by
  rw [physicalTransition_by_triangles]
  simp only [ContinuousLinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
    ContinuousLinearMap.sum_apply,Finset.sum_apply,triangleBlock_coeff]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have one (u v : CutEdge g) :
      (∑ i : CutEdge g, if u∈physicalFace g os hw a ∧
          i∈physicalFace g os hw a ∧ i≠u then (Pi.single v 1 : CutEdge g→ℝ) i else 0) =
      (if u∈physicalFace g os hw a ∧ v∈physicalFace g os hw a ∧ v≠u then (1:ℝ) else 0) := by
    rw [Finset.sum_eq_single v]
    · simp [Pi.single_apply]
    · intro j _ hj
      simp [Pi.single_apply,hj]
    · simp
  rw [one,one]
  simp only [and_comm, and_left_comm, and_assoc, ne_comm]

end
end JSP960.TrueFourCycle
