module

public import Response.SAT.GDiagonalCode
@[expose] public section

namespace Response.SAT.Frame.Diag
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 60000000

private theorem chunk75 : run 75 5 = true := by decide +kernel
private theorem chunk80 : run 80 5 = true := by decide +kernel
private theorem chunk85 : run 85 5 = true := by decide +kernel
private theorem chunk90 : run 90 5 = true := by decide +kernel
private theorem chunk95 : run 95 5 = true := by decide +kernel
private theorem chunk100 : run 100 5 = true := by decide +kernel
private theorem chunk105 : run 105 5 = true := by decide +kernel
private theorem chunk110 : run 110 5 = true := by decide +kernel
private theorem chunk115 : run 115 5 = true := by decide +kernel
private theorem chunk120 : run 120 5 = true := by decide +kernel

theorem passed_75 (d : ℕ) (hl : 75 ≤ d) (hu : d < 125) : passed d = true := by
  by_cases h80 : d < 80
  · exact extract chunk75 (by omega) (by omega)
  by_cases h85 : d < 85
  · exact extract chunk80 (by omega) (by omega)
  by_cases h90 : d < 90
  · exact extract chunk85 (by omega) (by omega)
  by_cases h95 : d < 95
  · exact extract chunk90 (by omega) (by omega)
  by_cases h100 : d < 100
  · exact extract chunk95 (by omega) (by omega)
  by_cases h105 : d < 105
  · exact extract chunk100 (by omega) (by omega)
  by_cases h110 : d < 110
  · exact extract chunk105 (by omega) (by omega)
  by_cases h115 : d < 115
  · exact extract chunk110 (by omega) (by omega)
  by_cases h120 : d < 120
  · exact extract chunk115 (by omega) (by omega)
  exact extract chunk120 (by omega) (by omega)

end Response.SAT.Frame.Diag
