module

public import Response.SATSign.WarningGrid.Basic
@[expose] public section

namespace Response.SATSign.WarningGrid

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem integerRow25 : integerRowOK 25=true := by decide +kernel

end Response.SATSign.WarningGrid
