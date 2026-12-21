module

public import SATDotRayHighQuote
public import SATDotRayProposed
@[expose] public section
namespace NorthCert
open Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
set_option maxHeartbeats 0
set_option maxRecDepth 26000
theorem tested : tests Proposed.hcash := by decide +kernel
#print axioms tested
end NorthCert
