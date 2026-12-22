module

public import SATDotRayV
public import SATDotRayPieces
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
theorem partP48 : testFrom 48 50 := by decide +kernel
theorem partP50 : testFrom 50 52 := by decide +kernel
theorem partP52 : testFrom 52 54 := by decide +kernel
theorem partP54 : testFrom 54 56 := by decide +kernel
theorem partP56 : testFrom 56 58 := by decide +kernel
theorem partP58 : testFrom 58 60 := by decide +kernel
theorem goodP48 : ∀ n, 48 ≤ n → n < 60 → ptestRow V n := by
  refine joinChecks (g:=ptestRow V) (a:=48) (b:=50) partP48 ?_
  refine joinChecks (g:=ptestRow V) (a:=50) (b:=52) partP50 ?_
  refine joinChecks (g:=ptestRow V) (a:=52) (b:=54) partP52 ?_
  refine joinChecks (g:=ptestRow V) (a:=54) (b:=56) partP54 ?_
  refine joinChecks (g:=ptestRow V) (a:=56) (b:=58) partP56 ?_
  refine joinChecks (g:=ptestRow V) (a:=58) (b:=60) partP58 ?_
  intro n hu hl
  omega
#print axioms goodP48
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
