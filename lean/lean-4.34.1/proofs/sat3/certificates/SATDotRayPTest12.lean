module

public import SATDotRayV
public import SATDotRayPieces
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
theorem partP12 : testFrom 12 14 := by decide +kernel
theorem partP14 : testFrom 14 16 := by decide +kernel
theorem partP16 : testFrom 16 18 := by decide +kernel
theorem partP18 : testFrom 18 20 := by decide +kernel
theorem partP20 : testFrom 20 22 := by decide +kernel
theorem partP22 : testFrom 22 24 := by decide +kernel
theorem goodP12 : ∀ n, 12 ≤ n → n < 24 → ptestRow V n := by
  refine joinChecks (g:=ptestRow V) (a:=12) (b:=14) partP12 ?_
  refine joinChecks (g:=ptestRow V) (a:=14) (b:=16) partP14 ?_
  refine joinChecks (g:=ptestRow V) (a:=16) (b:=18) partP16 ?_
  refine joinChecks (g:=ptestRow V) (a:=18) (b:=20) partP18 ?_
  refine joinChecks (g:=ptestRow V) (a:=20) (b:=22) partP20 ?_
  refine joinChecks (g:=ptestRow V) (a:=22) (b:=24) partP22 ?_
  intro n hu hl
  omega
#print axioms goodP12
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
