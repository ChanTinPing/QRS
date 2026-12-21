module

public import Response.SAT.GDiagonalCode
@[expose] public section

namespace Response.SAT.Frame.Diag
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 60000000

private theorem chunk30 : run 30 5 = true := by decide +kernel
private theorem chunk35 : run 35 5 = true := by decide +kernel
private theorem chunk40 : run 40 5 = true := by decide +kernel
private theorem chunk45 : run 45 5 = true := by decide +kernel
private theorem chunk50 : run 50 5 = true := by decide +kernel
private theorem chunk55 : run 55 5 = true := by decide +kernel
private theorem chunk60 : run 60 5 = true := by decide +kernel
private theorem chunk65 : run 65 5 = true := by decide +kernel
private theorem chunk70 : run 70 5 = true := by decide +kernel

theorem passed_30 (d : ℕ) (hl : 30 ≤ d) (hu : d < 75) : passed d = true := by
  by_cases h35 : d < 35
  · exact extract chunk30 (by omega) (by omega)
  by_cases h40 : d < 40
  · exact extract chunk35 (by omega) (by omega)
  by_cases h45 : d < 45
  · exact extract chunk40 (by omega) (by omega)
  by_cases h50 : d < 50
  · exact extract chunk45 (by omega) (by omega)
  by_cases h55 : d < 55
  · exact extract chunk50 (by omega) (by omega)
  by_cases h60 : d < 60
  · exact extract chunk55 (by omega) (by omega)
  by_cases h65 : d < 65
  · exact extract chunk60 (by omega) (by omega)
  by_cases h70 : d < 70
  · exact extract chunk65 (by omega) (by omega)
  exact extract chunk70 (by omega) (by omega)

end Response.SAT.Frame.Diag
