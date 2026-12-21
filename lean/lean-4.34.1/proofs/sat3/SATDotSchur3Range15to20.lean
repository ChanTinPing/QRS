module

public import SATSchurRanges
public import SATDotSchur3_15
public import SATDotSchur3_16
public import SATDotSchur3_17
public import SATDotSchur3_18
public import SATDotSchur3_19
public import SATDotSchur3_20
@[expose] public section

/-! The next six real order-three chart inequalities for the pinned node list.
This only fills indices 15 through 20; it is not all of Prices₃. -/
namespace Response.SATSign.Middle
open Response.SATSign

theorem dot_order_three_15_21 : CertifiedRange nullSchurNodeRows3 true 15 21 :=
  CertifiedRange.join (CertifiedRange.join (CertifiedRange.join (CertifiedRange.join (CertifiedRange.join ((singleton_range nullSchurDotRow3_15)) (singleton_range nullSchurDotRow3_16)) (singleton_range nullSchurDotRow3_17)) (singleton_range nullSchurDotRow3_18)) (singleton_range nullSchurDotRow3_19)) (singleton_range nullSchurDotRow3_20)

#print axioms dot_order_three_15_21
end Response.SATSign.Middle
