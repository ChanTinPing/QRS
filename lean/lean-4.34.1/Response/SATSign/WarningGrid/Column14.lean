import Response.SATSign.WarningGrid.Basic

namespace Response.SATSign.WarningGrid

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem integerRow14 : integerRowOK 14=true := by decide +kernel

end Response.SATSign.WarningGrid
