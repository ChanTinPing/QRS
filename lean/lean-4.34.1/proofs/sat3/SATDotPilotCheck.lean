module

public import SATDotPilotInt
@[expose] public section

namespace Response.SATModel.Field.Mesh.Ray.Pilot

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option Elab.async false

/-- Three bounds on the same 1593 orders. The second subtracts
the mass used at small orders from the available tail budget. -/
theorem checked : bill 1593 ≤ 806*10^25 ∧ 3142*10^7 ≤ sav 1593 ∧
    sqs 1593 ≤ 384*10^17 := by decide +kernel

#print axioms checked
end Response.SATModel.Field.Mesh.Ray.Pilot

