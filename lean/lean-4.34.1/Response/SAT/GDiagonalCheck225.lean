module

public import Response.SAT.GDiagonalCode
@[expose] public section

namespace Response.SAT.Frame.Diag
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 60000000

private theorem chunk225 : run 225 5 = true := by decide +kernel
private theorem chunk230 : run 230 5 = true := by decide +kernel
private theorem chunk235 : run 235 5 = true := by decide +kernel
private theorem chunk240 : run 240 5 = true := by decide +kernel
private theorem chunk245 : run 245 5 = true := by decide +kernel
private theorem chunk250 : run 250 5 = true := by decide +kernel
private theorem chunk255 : run 255 5 = true := by decide +kernel
private theorem chunk260 : run 260 5 = true := by decide +kernel
private theorem chunk265 : run 265 5 = true := by decide +kernel
private theorem chunk270 : run 270 5 = true := by decide +kernel

theorem passed_225 (d : ℕ) (hl : 225 ≤ d) (hu : d < 275) : passed d = true := by
  by_cases h230 : d < 230
  · exact extract chunk225 (by omega) (by omega)
  by_cases h235 : d < 235
  · exact extract chunk230 (by omega) (by omega)
  by_cases h240 : d < 240
  · exact extract chunk235 (by omega) (by omega)
  by_cases h245 : d < 245
  · exact extract chunk240 (by omega) (by omega)
  by_cases h250 : d < 250
  · exact extract chunk245 (by omega) (by omega)
  by_cases h255 : d < 255
  · exact extract chunk250 (by omega) (by omega)
  by_cases h260 : d < 260
  · exact extract chunk255 (by omega) (by omega)
  by_cases h265 : d < 265
  · exact extract chunk260 (by omega) (by omega)
  by_cases h270 : d < 270
  · exact extract chunk265 (by omega) (by omega)
  exact extract chunk270 (by omega) (by omega)

end Response.SAT.Frame.Diag
