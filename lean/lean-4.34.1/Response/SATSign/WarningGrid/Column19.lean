import Response.SATSign.WarningGrid.Basic

namespace Response.SATSign.WarningGrid

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem integerRow19 : integerRowOK 19=true := by decide +kernel

end Response.SATSign.WarningGrid
