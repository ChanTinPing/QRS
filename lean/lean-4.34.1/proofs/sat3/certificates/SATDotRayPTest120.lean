module

public import SATDotRayV
public import SATDotRayPieces
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
theorem partP120 : testFrom 120 122 := by decide +kernel
theorem partP122 : testFrom 122 124 := by decide +kernel
theorem goodP120 : ∀ n, 120 ≤ n → n < 124 → ptestRow V n := by
  refine joinChecks (g:=ptestRow V) (a:=120) (b:=122) partP120 ?_
  refine joinChecks (g:=ptestRow V) (a:=122) (b:=124) partP122 ?_
  intro n hu hl
  omega
#print axioms goodP120
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
