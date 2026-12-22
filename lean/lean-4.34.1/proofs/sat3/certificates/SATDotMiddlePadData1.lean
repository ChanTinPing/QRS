module

public import SATDotMiddlePadBase
@[expose] public section
namespace Response.SATSign.DotMoment
set_option maxHeartbeats 0
set_option maxRecDepth 16000
theorem padExact4 : padRow compactOldUnits 4=681197117357523928918491521486367 := by decide +kernel
theorem padExact5 : padRow compactOldUnits 5=501987406995639951728281501663840 := by decide +kernel
theorem padExact6 : padRow compactOldUnits 6=382937466718727468951776638310823 := by decide +kernel
theorem padExact7 : padRow compactOldUnits 7=299897045160482639418623573874590 := by decide +kernel
end Response.SATSign.DotMoment
