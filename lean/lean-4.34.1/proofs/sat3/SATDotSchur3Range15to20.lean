import SATSchurRanges
import SATDotSchur3_15
import SATDotSchur3_16
import SATDotSchur3_17
import SATDotSchur3_18
import SATDotSchur3_19
import SATDotSchur3_20

/-! The next six real order-three chart inequalities for the pinned node list.
This only fills indices 15 through 20; it is not all of Prices₃. -/
namespace Response.SATSign.Middle
open Response.SATSign

theorem dot_order_three_15_21 : CertifiedRange nullSchurNodeRows3 true 15 21 :=
  CertifiedRange.join (CertifiedRange.join (CertifiedRange.join (CertifiedRange.join (CertifiedRange.join ((singleton_range nullSchurDotRow3_15)) (singleton_range nullSchurDotRow3_16)) (singleton_range nullSchurDotRow3_17)) (singleton_range nullSchurDotRow3_18)) (singleton_range nullSchurDotRow3_19)) (singleton_range nullSchurDotRow3_20)

#print axioms dot_order_three_15_21
end Response.SATSign.Middle
