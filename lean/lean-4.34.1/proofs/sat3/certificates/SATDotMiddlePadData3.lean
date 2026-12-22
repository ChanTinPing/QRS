module

public import SATDotMiddlePadBase
@[expose] public section
namespace Response.SATSign.DotMoment
set_option maxHeartbeats 0
set_option maxRecDepth 16000
theorem padExact12 : padRow compactOldUnits 12=116133442495677544336664178154915 := by decide +kernel
theorem padExact13 : padRow compactOldUnits 13=98789300040281927249908526969084 := by decide +kernel
theorem padExact14 : padRow compactOldUnits 14=85970581685904585661044894910539 := by decide +kernel
theorem padExact15 : padRow compactOldUnits 15=75099425499766724436282683502363 := by decide +kernel
end Response.SATSign.DotMoment
