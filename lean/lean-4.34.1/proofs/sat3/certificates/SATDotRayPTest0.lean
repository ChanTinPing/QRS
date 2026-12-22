module

public import SATDotRayV
public import SATDotRayPieces
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
theorem partP0 : testFrom 0 2 := by decide +kernel
theorem partP2 : testFrom 2 4 := by decide +kernel
theorem partP4 : testFrom 4 6 := by decide +kernel
theorem partP6 : testFrom 6 8 := by decide +kernel
theorem partP8 : testFrom 8 10 := by decide +kernel
theorem partP10 : testFrom 10 12 := by decide +kernel
theorem goodP0 : ∀ n, 0 ≤ n → n < 12 → ptestRow V n := by
  refine joinChecks (g:=ptestRow V) (a:=0) (b:=2) partP0 ?_
  refine joinChecks (g:=ptestRow V) (a:=2) (b:=4) partP2 ?_
  refine joinChecks (g:=ptestRow V) (a:=4) (b:=6) partP4 ?_
  refine joinChecks (g:=ptestRow V) (a:=6) (b:=8) partP6 ?_
  refine joinChecks (g:=ptestRow V) (a:=8) (b:=10) partP8 ?_
  refine joinChecks (g:=ptestRow V) (a:=10) (b:=12) partP10 ?_
  intro n hu hl
  omega
#print axioms goodP0
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
