module

public import SATDotSchurChunkCertificate
@[expose] public section

/-! Kernel check of order 3, row 14 (zero based). -/
namespace Response.SATSign

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem nullSchurRow3_14 :
    NullSchurNodeCheck 3 28 32 (nullSchurNodeRows3.getD 14 ⟨0,0,[]⟩) true := by
  dot_schur_chunk_certificate

#print axioms nullSchurRow3_14
end Response.SATSign
