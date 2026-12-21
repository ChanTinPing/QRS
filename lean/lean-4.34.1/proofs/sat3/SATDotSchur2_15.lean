module

public import SATSchurBitTrace
@[expose] public section

/-! Kernel check of the pinned order-two Schur row 15. -/
namespace Response.SATSign
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem nullSchurDotRow2_15 :
    NullSchurNodeCheck 5 27 32 (nullSchurNodeRows2.getD 15 ⟨0,0,[]⟩) false := by
  schur_packed_certificate

#print axioms nullSchurDotRow2_15
end Response.SATSign
