module

public import SATDotSchur2Block00
public import SATDotSchur2Block01
public import SATDotSchur2Block02
public import SATDotSchur2Block03
public import SATDotSchur2Block04
public import SATDotSchur2Block05
public import SATDotSchur2Block06
public import SATDotSchur2Block07
public import SATDotSchur2Block08
public import SATDotSchur2Block09
public import SATDotSchur2Block10
public import SATDotSchur2Block11
public import SATDotSchur2Block12
public import SATDotSchur2Block13
public import SATDotSchur2Block14
public import SATDotSchur2Block15
@[expose] public section

namespace Response.SATSign.DotSparse2

theorem sparse_grid_checked : GridChecks := by
  intro i hi
  by_cases h00 : i < 8
  · exact cellBlock00 i (by omega) h00
  by_cases h01 : i < 16
  · exact cellBlock01 i (by omega) h01
  by_cases h02 : i < 24
  · exact cellBlock02 i (by omega) h02
  by_cases h03 : i < 32
  · exact cellBlock03 i (by omega) h03
  by_cases h04 : i < 40
  · exact cellBlock04 i (by omega) h04
  by_cases h05 : i < 48
  · exact cellBlock05 i (by omega) h05
  by_cases h06 : i < 56
  · exact cellBlock06 i (by omega) h06
  by_cases h07 : i < 64
  · exact cellBlock07 i (by omega) h07
  by_cases h08 : i < 72
  · exact cellBlock08 i (by omega) h08
  by_cases h09 : i < 80
  · exact cellBlock09 i (by omega) h09
  by_cases h10 : i < 88
  · exact cellBlock10 i (by omega) h10
  by_cases h11 : i < 96
  · exact cellBlock11 i (by omega) h11
  by_cases h12 : i < 104
  · exact cellBlock12 i (by omega) h12
  by_cases h13 : i < 112
  · exact cellBlock13 i (by omega) h13
  by_cases h14 : i < 120
  · exact cellBlock14 i (by omega) h14
  exact cellBlock15 i (by omega) hi

#print axioms sparse_grid_checked
end Response.SATSign.DotSparse2
