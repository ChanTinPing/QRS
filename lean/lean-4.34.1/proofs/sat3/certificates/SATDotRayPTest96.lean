module

public import SATDotRayV
public import SATDotRayPieces
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
theorem partP96 : testFrom 96 98 := by decide +kernel
theorem partP98 : testFrom 98 100 := by decide +kernel
theorem partP100 : testFrom 100 102 := by decide +kernel
theorem partP102 : testFrom 102 104 := by decide +kernel
theorem partP104 : testFrom 104 106 := by decide +kernel
theorem partP106 : testFrom 106 108 := by decide +kernel
theorem goodP96 : ∀ n, 96 ≤ n → n < 108 → ptestRow V n := by
  refine joinChecks (g:=ptestRow V) (a:=96) (b:=98) partP96 ?_
  refine joinChecks (g:=ptestRow V) (a:=98) (b:=100) partP98 ?_
  refine joinChecks (g:=ptestRow V) (a:=100) (b:=102) partP100 ?_
  refine joinChecks (g:=ptestRow V) (a:=102) (b:=104) partP102 ?_
  refine joinChecks (g:=ptestRow V) (a:=104) (b:=106) partP104 ?_
  refine joinChecks (g:=ptestRow V) (a:=106) (b:=108) partP106 ?_
  intro n hu hl
  omega
#print axioms goodP96
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
