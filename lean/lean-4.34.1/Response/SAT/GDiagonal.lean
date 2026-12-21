module

public import Response.SAT.GDiagonalBridge
public import Response.SAT.GDiagonalCheck0
public import Response.SAT.GDiagonalCheck30
public import Response.SAT.GDiagonalCheck75
public import Response.SAT.GDiagonalCheck125
public import Response.SAT.GDiagonalCheck175
public import Response.SAT.GDiagonalCheck225
@[expose] public section

/-! Every positive and negative coefficient and every grid node for the
moving price are checked by the kernel. The 275 indices cover both
directions of the moving rectangle and the full boundary suffix. -/

namespace Response.SAT.Frame.Diag

theorem all_rows : Checked := by
  intro d hd
  by_cases h30 : d < 30
  · exact passed_0 d (by omega) h30
  by_cases h75 : d < 75
  · exact passed_30 d (by omega) h75
  by_cases h125 : d < 125
  · exact passed_75 d (by omega) h125
  by_cases h175 : d < 175
  · exact passed_125 d (by omega) h175
  by_cases h225 : d < 225
  · exact passed_175 d (by omega) h225
  exact passed_225 d (by omega) hd

theorem certified : GridTable := to_table all_rows

end Response.SAT.Frame.Diag
