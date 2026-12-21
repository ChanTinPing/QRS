module

public import Response.SAT.GDiagonalCode
@[expose] public section

namespace Response.SAT.Frame.Diag
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 60000000

private theorem chunk125 : run 125 5 = true := by decide +kernel
private theorem chunk130 : run 130 5 = true := by decide +kernel
private theorem chunk135 : run 135 5 = true := by decide +kernel
private theorem chunk140 : run 140 5 = true := by decide +kernel
private theorem chunk145 : run 145 5 = true := by decide +kernel
private theorem chunk150 : run 150 5 = true := by decide +kernel
private theorem chunk155 : run 155 5 = true := by decide +kernel
private theorem chunk160 : run 160 5 = true := by decide +kernel
private theorem chunk165 : run 165 5 = true := by decide +kernel
private theorem chunk170 : run 170 5 = true := by decide +kernel

theorem passed_125 (d : ℕ) (hl : 125 ≤ d) (hu : d < 175) : passed d = true := by
  by_cases h130 : d < 130
  · exact extract chunk125 (by omega) (by omega)
  by_cases h135 : d < 135
  · exact extract chunk130 (by omega) (by omega)
  by_cases h140 : d < 140
  · exact extract chunk135 (by omega) (by omega)
  by_cases h145 : d < 145
  · exact extract chunk140 (by omega) (by omega)
  by_cases h150 : d < 150
  · exact extract chunk145 (by omega) (by omega)
  by_cases h155 : d < 155
  · exact extract chunk150 (by omega) (by omega)
  by_cases h160 : d < 160
  · exact extract chunk155 (by omega) (by omega)
  by_cases h165 : d < 165
  · exact extract chunk160 (by omega) (by omega)
  by_cases h170 : d < 170
  · exact extract chunk165 (by omega) (by omega)
  exact extract chunk170 (by omega) (by omega)

end Response.SAT.Frame.Diag
