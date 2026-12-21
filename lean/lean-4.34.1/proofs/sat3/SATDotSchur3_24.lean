module

public import SATSchurBitTrace
@[expose] public section

/-! Kernel check of the pinned order-three Schur row 24. -/
namespace Response.SATSign
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem nullSchurDotRow3_24 :
    NullSchurNodeCheck 7 28 32 (nullSchurNodeRows3.getD 24 ⟨0,0,[]⟩) true := by
  schur_packed_certificate

#print axioms nullSchurDotRow3_24
end Response.SATSign
