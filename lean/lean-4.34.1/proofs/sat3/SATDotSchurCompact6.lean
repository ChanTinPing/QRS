module

public import SATDotSchurChunkCertificate
@[expose] public section

/-! Kernel check of the pinned already-checked order-three Schur row 6. -/
namespace Response.SATSign
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem nullSchurRow3_6 :
    NullSchurNodeCheck 0 28 32 (nullSchurNodeRows3.getD 6 ⟨0,0,[]⟩) true := by
  dot_schur_chunk_certificate

#print axioms nullSchurRow3_6
end Response.SATSign
