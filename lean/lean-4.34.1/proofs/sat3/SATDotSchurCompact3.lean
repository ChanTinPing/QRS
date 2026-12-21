module

public import SATDotSchurChunkCertificate
@[expose] public section

/-! Kernel check of the pinned already-checked order-three Schur row 3. -/
namespace Response.SATSign
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem nullSchurRow3_3 :
    NullSchurNodeCheck 0 28 32 (nullSchurNodeRows3.getD 3 ⟨0,0,[]⟩) true := by
  dot_schur_chunk_certificate

#print axioms nullSchurRow3_3
end Response.SATSign
