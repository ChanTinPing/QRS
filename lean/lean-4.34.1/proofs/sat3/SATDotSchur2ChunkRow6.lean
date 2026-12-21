module

public import SATDotSchurChunkCertificate
@[expose] public section

/-! Kernel check of order 2, row 6 (zero based). -/
namespace Response.SATSign

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem nullSchurDotChunkRow2_6 :
    NullSchurNodeCheck 2 27 32 (nullSchurNodeRows2.getD 6 ⟨0,0,[]⟩) false := by
  dot_schur_chunk_certificate

#print axioms nullSchurDotChunkRow2_6
end Response.SATSign
