module

public import SATDotSchurChunkCertificate
@[expose] public section

/-! Kernel check of order 3, row 12 (zero based). -/
namespace Response.SATSign

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem nullSchurRow3_12 :
    NullSchurNodeCheck 3 28 32 (nullSchurNodeRows3.getD 12 ⟨0,0,[]⟩) true := by
  dot_schur_chunk_certificate

#print axioms nullSchurRow3_12
end Response.SATSign
