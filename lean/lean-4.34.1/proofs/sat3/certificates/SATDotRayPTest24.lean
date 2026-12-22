module

public import SATDotRayV
public import SATDotRayPieces
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
theorem partP24 : testFrom 24 26 := by decide +kernel
theorem partP26 : testFrom 26 28 := by decide +kernel
theorem partP28 : testFrom 28 30 := by decide +kernel
theorem partP30 : testFrom 30 32 := by decide +kernel
theorem partP32 : testFrom 32 34 := by decide +kernel
theorem partP34 : testFrom 34 36 := by decide +kernel
theorem goodP24 : ∀ n, 24 ≤ n → n < 36 → ptestRow V n := by
  refine joinChecks (g:=ptestRow V) (a:=24) (b:=26) partP24 ?_
  refine joinChecks (g:=ptestRow V) (a:=26) (b:=28) partP26 ?_
  refine joinChecks (g:=ptestRow V) (a:=28) (b:=30) partP28 ?_
  refine joinChecks (g:=ptestRow V) (a:=30) (b:=32) partP30 ?_
  refine joinChecks (g:=ptestRow V) (a:=32) (b:=34) partP32 ?_
  refine joinChecks (g:=ptestRow V) (a:=34) (b:=36) partP34 ?_
  intro n hu hl
  omega
#print axioms goodP24
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
