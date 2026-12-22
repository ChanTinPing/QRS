module

public import SATDotRayV
public import SATDotRayPieces
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
theorem partP72 : testFrom 72 74 := by decide +kernel
theorem partP74 : testFrom 74 76 := by decide +kernel
theorem partP76 : testFrom 76 78 := by decide +kernel
theorem partP78 : testFrom 78 80 := by decide +kernel
theorem partP80 : testFrom 80 82 := by decide +kernel
theorem partP82 : testFrom 82 84 := by decide +kernel
theorem goodP72 : ∀ n, 72 ≤ n → n < 84 → ptestRow V n := by
  refine joinChecks (g:=ptestRow V) (a:=72) (b:=74) partP72 ?_
  refine joinChecks (g:=ptestRow V) (a:=74) (b:=76) partP74 ?_
  refine joinChecks (g:=ptestRow V) (a:=76) (b:=78) partP76 ?_
  refine joinChecks (g:=ptestRow V) (a:=78) (b:=80) partP78 ?_
  refine joinChecks (g:=ptestRow V) (a:=80) (b:=82) partP80 ?_
  refine joinChecks (g:=ptestRow V) (a:=82) (b:=84) partP82 ?_
  intro n hu hl
  omega
#print axioms goodP72
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
