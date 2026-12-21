module

public import BookJointSurvivalActualDecoded
public import BookPrivateCavityBannedPairIntegration
public import BookPrivateCavityUnitSupport
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.PreparedCalibration
open MeasureTheory

theorem shapeReplayScanner_eq_callScan {g : Graph} {os : List Offer}
    (F : LabelledPlane PhysicalShapeNode) (B n : ℕ) (t : ℝ) (q : ShapeAssayRequest) :
    shapeReplayScanner (g:=g) (os:=os) F B n t q =
      callScan (rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g q)) n t :=
  rfl

theorem shapeReplay_probability_eq_callMass {g : Graph} {os : List Offer}
    (F : LabelledPlane PhysicalShapeNode) (B n : ℕ) (t : ℝ) (q : ShapeAssayRequest) :
    (Measure.pi (fun _ : Address Unit g (trimOffers os F.shapeBan) B => clockMeasure))
      {x | ((shapeReplayScanner F B n t q).run x).2 = true} =
    callMass (rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g q)) n t :=
  rfl

end JSP960.BookPrivateCavity

