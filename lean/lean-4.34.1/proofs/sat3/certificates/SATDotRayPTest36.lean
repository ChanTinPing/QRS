module

public import SATDotRayV
public import SATDotRayPieces
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
theorem partP36 : testFrom 36 38 := by decide +kernel
theorem partP38 : testFrom 38 40 := by decide +kernel
theorem partP40 : testFrom 40 42 := by decide +kernel
theorem partP42 : testFrom 42 44 := by decide +kernel
theorem partP44 : testFrom 44 46 := by decide +kernel
theorem partP46 : testFrom 46 48 := by decide +kernel
theorem goodP36 : ∀ n, 36 ≤ n → n < 48 → ptestRow V n := by
  refine joinChecks (g:=ptestRow V) (a:=36) (b:=38) partP36 ?_
  refine joinChecks (g:=ptestRow V) (a:=38) (b:=40) partP38 ?_
  refine joinChecks (g:=ptestRow V) (a:=40) (b:=42) partP40 ?_
  refine joinChecks (g:=ptestRow V) (a:=42) (b:=44) partP42 ?_
  refine joinChecks (g:=ptestRow V) (a:=44) (b:=46) partP44 ?_
  refine joinChecks (g:=ptestRow V) (a:=46) (b:=48) partP46 ?_
  intro n hu hl
  omega
#print axioms goodP36
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
