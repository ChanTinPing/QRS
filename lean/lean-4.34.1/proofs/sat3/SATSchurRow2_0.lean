module

public import SATSchurBitTrace
@[expose] public section

/-! Kernel check of order 2, row 0 (zero based). -/
namespace Response.SATSign

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem nullSchurRow2_0 :
    NullSchurNodeCheck 3 27 32 (nullSchurNodeRows2.getD 0 ⟨0,0,[]⟩) false := by
  schur_packed_certificate

#print axioms nullSchurRow2_0
end Response.SATSign
