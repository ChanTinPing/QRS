module

public import SATDotSchurThreePrefix
public import SATNullSchurEndpointOne
public import SATDotSchur3Range15to20
public import SATDotSchurCompact1
public import SATDotSchurCompact2
public import SATDotSchurCompact3
public import SATDotSchurCompact4
public import SATDotSchurCompact5
public import SATDotSchurCompact6
public import SATDotSchurCompact7
public import SATDotSchurCompact8
public import SATDotSchurCompact9
public import SATDotSchurCompact10
public import SATDotSchurCompact11
public import SATDotSchurCompact12
public import SATDotSchurCompact13
public import SATDotSchurCompact14
public import SATDotSchur3_21
public import SATDotSchur3_22
public import SATDotSchur3_23
public import SATDotSchur3_24
public import SATDotSchur3_25
public import SATDotSchur3_26
public import SATDotSchur3_27
@[expose] public section

/-! Actual order-three Schur scalar comparison. All 28 genuine nodes
are checked using Bernstein; the last interval is analytical. -/

namespace Response.SATSign.Middle
theorem dotCertifiedThreeRows : CertifiedRange nullSchurNodeRows3 true 0 28 := by
  have h0 : CertifiedRange nullSchurNodeRows3 true 0 1 :=
    singleton_range (i:=0) (show NullSchurNodeCheck 0 28 32 (nullSchurNodeRows3.getD 0 ⟨0,0,[]⟩) true from
      nullSchurFirstRow3_checked)
  have h1 : CertifiedRange nullSchurNodeRows3 true 1 2 :=
    singleton_range (i:=1) nullSchurRow3_1
  have h2 : CertifiedRange nullSchurNodeRows3 true 2 3 :=
    singleton_range (i:=2) nullSchurRow3_2
  have h3 : CertifiedRange nullSchurNodeRows3 true 3 4 :=
    singleton_range (i:=3) nullSchurRow3_3
  have h4 : CertifiedRange nullSchurNodeRows3 true 4 5 :=
    singleton_range (i:=4) nullSchurRow3_4
  have h5 : CertifiedRange nullSchurNodeRows3 true 5 6 :=
    singleton_range (i:=5) nullSchurRow3_5
  have h6 : CertifiedRange nullSchurNodeRows3 true 6 7 :=
    singleton_range (i:=6) nullSchurRow3_6
  have h7 : CertifiedRange nullSchurNodeRows3 true 7 8 :=
    singleton_range (i:=7) nullSchurRow3_7
  have h8 : CertifiedRange nullSchurNodeRows3 true 8 9 :=
    singleton_range (i:=8) nullSchurRow3_8
  have h9 : CertifiedRange nullSchurNodeRows3 true 9 10 :=
    singleton_range (i:=9) nullSchurRow3_9
  have h10 : CertifiedRange nullSchurNodeRows3 true 10 11 :=
    singleton_range (i:=10) nullSchurRow3_10
  have h11 : CertifiedRange nullSchurNodeRows3 true 11 12 :=
    singleton_range (i:=11) nullSchurRow3_11
  have h12 : CertifiedRange nullSchurNodeRows3 true 12 13 :=
    singleton_range (i:=12) nullSchurRow3_12
  have h13 : CertifiedRange nullSchurNodeRows3 true 13 14 :=
    singleton_range (i:=13) nullSchurRow3_13
  have h14 : CertifiedRange nullSchurNodeRows3 true 14 15 :=
    singleton_range (i:=14) nullSchurRow3_14
  have h21 : CertifiedRange nullSchurNodeRows3 true 21 22 :=
    singleton_range (i:=21) nullSchurDotRow3_21
  have h22 : CertifiedRange nullSchurNodeRows3 true 22 23 :=
    singleton_range (i:=22) nullSchurDotRow3_22
  have h23 : CertifiedRange nullSchurNodeRows3 true 23 24 :=
    singleton_range (i:=23) nullSchurDotRow3_23
  have h24 : CertifiedRange nullSchurNodeRows3 true 24 25 :=
    singleton_range (i:=24) nullSchurDotRow3_24
  have h25 : CertifiedRange nullSchurNodeRows3 true 25 26 :=
    singleton_range (i:=25) nullSchurDotRow3_25
  have h26 : CertifiedRange nullSchurNodeRows3 true 26 27 :=
    singleton_range (i:=26) nullSchurDotRow3_26
  have h27 : CertifiedRange nullSchurNodeRows3 true 27 28 :=
    singleton_range (i:=27) nullSchurDotRow3_27
  exact (((((((((((((((((((((h0.join h1).join h2).join h3).join h4).join h5).join h6).join h7).join h8).join h9).join h10).join h11).join h12).join h13).join h14).join dot_order_three_15_21).join h21).join h22).join h23).join h24).join h25).join h26).join h27

theorem dotTest₃ : Test₃ := test₃_of_short_rows dotCertifiedThreeRows

#print axioms dotCertifiedThreeRows
#print axioms dotTest₃
end Response.SATSign.Middle
