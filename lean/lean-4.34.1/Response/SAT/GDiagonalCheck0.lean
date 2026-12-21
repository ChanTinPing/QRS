module

public import Response.SAT.GDiagonalCode
@[expose] public section

namespace Response.SAT.Frame.Diag
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 60000000

private theorem chunk0 : run 0 5 = true := by decide +kernel
private theorem chunk5 : run 5 5 = true := by decide +kernel
private theorem chunk10 : run 10 5 = true := by decide +kernel
private theorem chunk15 : run 15 5 = true := by decide +kernel
private theorem chunk20 : run 20 5 = true := by decide +kernel
private theorem chunk25 : run 25 5 = true := by decide +kernel

theorem passed_0 (d : ℕ) (hl : 0 ≤ d) (hu : d < 30) : passed d = true := by
  by_cases h5 : d < 5
  · exact extract chunk0 (by omega) (by omega)
  by_cases h10 : d < 10
  · exact extract chunk5 (by omega) (by omega)
  by_cases h15 : d < 15
  · exact extract chunk10 (by omega) (by omega)
  by_cases h20 : d < 20
  · exact extract chunk15 (by omega) (by omega)
  by_cases h25 : d < 25
  · exact extract chunk20 (by omega) (by omega)
  exact extract chunk25 (by omega) (by omega)

end Response.SAT.Frame.Diag
