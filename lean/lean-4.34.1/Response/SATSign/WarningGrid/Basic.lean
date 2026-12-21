module

public import Response.SATSign.FaceHighGridSum
@[expose] public section

namespace Response.SATSign.WarningGrid
open Response.SATModel.Field
open Response.ER (Law)

def certificateScale : ℕ := 10^16

/-- Exact one-sided row comparison, evaluated by the kernel on the
integers.  The common denominators of the grids are 10^36 and 10^44;
the factor 10^8 brings their pair weights onto the same grid. -/
def integerRowOK (t : ℕ) : Bool :=
  decide (pairHi certificateScale t old ≤
    10^8 * pairLo certificateScale t new+10^51)

end Response.SATSign.WarningGrid
