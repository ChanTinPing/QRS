module

public import SATSchurBitTrace
@[expose] public section

/-! Kernel check of the pinned order-three Schur row 22. -/
namespace Response.SATSign
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem nullSchurDotRow3_22 :
    NullSchurNodeCheck 5 28 32 (nullSchurNodeRows3.getD 22 ⟨0,0,[]⟩) true := by
  schur_packed_certificate

#print axioms nullSchurDotRow3_22
end Response.SATSign
