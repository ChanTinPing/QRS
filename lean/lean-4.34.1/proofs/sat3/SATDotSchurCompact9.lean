module

public import SATDotSchurChunkCertificate
@[expose] public section

/-! Kernel check of order 3, row 9 (zero based). -/
namespace Response.SATSign

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem nullSchurRow3_9 :
    NullSchurNodeCheck 1 28 32 (nullSchurNodeRows3.getD 9 ⟨0,0,[]⟩) true := by
  dot_schur_chunk_certificate

#print axioms nullSchurRow3_9
end Response.SATSign
