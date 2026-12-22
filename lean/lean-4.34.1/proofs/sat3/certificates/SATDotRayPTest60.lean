module

public import SATDotRayV
public import SATDotRayPieces
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
theorem partP60 : testFrom 60 62 := by decide +kernel
theorem partP62 : testFrom 62 64 := by decide +kernel
theorem partP64 : testFrom 64 66 := by decide +kernel
theorem partP66 : testFrom 66 68 := by decide +kernel
theorem partP68 : testFrom 68 70 := by decide +kernel
theorem partP70 : testFrom 70 72 := by decide +kernel
theorem goodP60 : ∀ n, 60 ≤ n → n < 72 → ptestRow V n := by
  refine joinChecks (g:=ptestRow V) (a:=60) (b:=62) partP60 ?_
  refine joinChecks (g:=ptestRow V) (a:=62) (b:=64) partP62 ?_
  refine joinChecks (g:=ptestRow V) (a:=64) (b:=66) partP64 ?_
  refine joinChecks (g:=ptestRow V) (a:=66) (b:=68) partP66 ?_
  refine joinChecks (g:=ptestRow V) (a:=68) (b:=70) partP68 ?_
  refine joinChecks (g:=ptestRow V) (a:=70) (b:=72) partP70 ?_
  intro n hu hl
  omega
#print axioms goodP60
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
