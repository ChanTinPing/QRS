module

public import SATDotRayV
public import SATDotRayPieces
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
theorem partP108 : testFrom 108 110 := by decide +kernel
theorem partP110 : testFrom 110 112 := by decide +kernel
theorem partP112 : testFrom 112 114 := by decide +kernel
theorem partP114 : testFrom 114 116 := by decide +kernel
theorem partP116 : testFrom 116 118 := by decide +kernel
theorem partP118 : testFrom 118 120 := by decide +kernel
theorem goodP108 : ∀ n, 108 ≤ n → n < 120 → ptestRow V n := by
  refine joinChecks (g:=ptestRow V) (a:=108) (b:=110) partP108 ?_
  refine joinChecks (g:=ptestRow V) (a:=110) (b:=112) partP110 ?_
  refine joinChecks (g:=ptestRow V) (a:=112) (b:=114) partP112 ?_
  refine joinChecks (g:=ptestRow V) (a:=114) (b:=116) partP114 ?_
  refine joinChecks (g:=ptestRow V) (a:=116) (b:=118) partP116 ?_
  refine joinChecks (g:=ptestRow V) (a:=118) (b:=120) partP118 ?_
  intro n hu hl
  omega
#print axioms goodP108
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
