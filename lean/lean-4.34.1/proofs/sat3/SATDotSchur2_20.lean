module

public import SATSchurBitTrace
@[expose] public section

/-! Kernel check of the pinned order-two Schur row 20. -/
namespace Response.SATSign
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem nullSchurDotRow2_20 :
    NullSchurNodeCheck 7 27 32 (nullSchurNodeRows2.getD 20 ⟨0,0,[]⟩) false := by
  schur_packed_certificate

#print axioms nullSchurDotRow2_20
end Response.SATSign
