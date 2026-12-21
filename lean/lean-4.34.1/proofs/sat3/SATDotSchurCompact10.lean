module

public import SATDotSchurChunkCertificate
@[expose] public section

/-! Kernel check of order 3, row 10 (zero based). -/
namespace Response.SATSign

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem nullSchurRow3_10 :
    NullSchurNodeCheck 1 28 32 (nullSchurNodeRows3.getD 10 ⟨0,0,[]⟩) true := by
  dot_schur_chunk_certificate

#print axioms nullSchurRow3_10
end Response.SATSign
