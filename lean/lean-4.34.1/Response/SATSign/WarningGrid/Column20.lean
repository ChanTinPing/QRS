module

public import Response.SATSign.WarningGrid.Basic
@[expose] public section

namespace Response.SATSign.WarningGrid

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem integerRow20 : integerRowOK 20=true := by decide +kernel

end Response.SATSign.WarningGrid
