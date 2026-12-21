module

public import BookPrivateCavitySameMStaticTrueDegreeGateClosedStability
public import BookPrivateCavityBridge
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter NormedSpace
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T : Type} [DecidableEq T]

/-- The marked incidence carrier is exactly the prior ungated operator,
not a changed transition with attenuation folded into its spectrum. -/
theorem degree_gate_incidence_eq_existing (C : Catalog (E := E) (T := T))
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q)) :
    C.degreeGateIncidence H=C.toPrivateIncidence H := by
  unfold Catalog.degreeGateIncidence Catalog.toPrivateIncidence
  congr 1
  funext e
  rw [Finset.map_eq_image]
  rfl

end
end JSP960.BookPrivateCavity
