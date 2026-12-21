module

public import Response.SATModel.Ticks
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

def fullBill : ℕ → ℕ
  | 0 => 0
  | n+1 => fullBill n + fee (n+1)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem full_test : fullBill 1593 ≤ 106^2*10^24 :=
  by decide +kernel
theorem final_tick : ticks 1593 + 3 ≤ 4*10^11 := by decide +kernel

#print axioms full_test
end Response.SATModel.Field.Mesh
