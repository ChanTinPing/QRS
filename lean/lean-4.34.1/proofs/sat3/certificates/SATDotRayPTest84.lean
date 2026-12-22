module

public import SATDotRayV
public import SATDotRayPieces
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
theorem partP84 : testFrom 84 86 := by decide +kernel
theorem partP86 : testFrom 86 88 := by decide +kernel
theorem partP88 : testFrom 88 90 := by decide +kernel
theorem partP90 : testFrom 90 92 := by decide +kernel
theorem partP92 : testFrom 92 94 := by decide +kernel
theorem partP94 : testFrom 94 96 := by decide +kernel
theorem goodP84 : ∀ n, 84 ≤ n → n < 96 → ptestRow V n := by
  refine joinChecks (g:=ptestRow V) (a:=84) (b:=86) partP84 ?_
  refine joinChecks (g:=ptestRow V) (a:=86) (b:=88) partP86 ?_
  refine joinChecks (g:=ptestRow V) (a:=88) (b:=90) partP88 ?_
  refine joinChecks (g:=ptestRow V) (a:=90) (b:=92) partP90 ?_
  refine joinChecks (g:=ptestRow V) (a:=92) (b:=94) partP92 ?_
  refine joinChecks (g:=ptestRow V) (a:=94) (b:=96) partP94 ?_
  intro n hu hl
  omega
#print axioms goodP84
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
