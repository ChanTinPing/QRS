module

public import Response.SAT.GDiagonalCode
@[expose] public section

namespace Response.SAT.Frame.Diag
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 60000000

private theorem chunk175 : run 175 5 = true := by decide +kernel
private theorem chunk180 : run 180 5 = true := by decide +kernel
private theorem chunk185 : run 185 5 = true := by decide +kernel
private theorem chunk190 : run 190 5 = true := by decide +kernel
private theorem chunk195 : run 195 5 = true := by decide +kernel
private theorem chunk200 : run 200 5 = true := by decide +kernel
private theorem chunk205 : run 205 5 = true := by decide +kernel
private theorem chunk210 : run 210 5 = true := by decide +kernel
private theorem chunk215 : run 215 5 = true := by decide +kernel
private theorem chunk220 : run 220 5 = true := by decide +kernel

theorem passed_175 (d : ℕ) (hl : 175 ≤ d) (hu : d < 225) : passed d = true := by
  by_cases h180 : d < 180
  · exact extract chunk175 (by omega) (by omega)
  by_cases h185 : d < 185
  · exact extract chunk180 (by omega) (by omega)
  by_cases h190 : d < 190
  · exact extract chunk185 (by omega) (by omega)
  by_cases h195 : d < 195
  · exact extract chunk190 (by omega) (by omega)
  by_cases h200 : d < 200
  · exact extract chunk195 (by omega) (by omega)
  by_cases h205 : d < 205
  · exact extract chunk200 (by omega) (by omega)
  by_cases h210 : d < 210
  · exact extract chunk205 (by omega) (by omega)
  by_cases h215 : d < 215
  · exact extract chunk210 (by omega) (by omega)
  by_cases h220 : d < 220
  · exact extract chunk215 (by omega) (by omega)
  exact extract chunk220 (by omega) (by omega)

end Response.SAT.Frame.Diag
