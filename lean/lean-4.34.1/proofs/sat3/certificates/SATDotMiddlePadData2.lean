module

public import SATDotMiddlePadBase
@[expose] public section
namespace Response.SATSign.DotMoment
set_option maxHeartbeats 0
set_option maxRecDepth 16000
theorem padExact8 : padRow compactOldUnits 8=239767161864179609210496807528768 := by decide +kernel
theorem padExact9 : padRow compactOldUnits 9=194918205072265476704882096856520 := by decide +kernel
theorem padExact10 : padRow compactOldUnits 10=162820267755114863389861251709928 := by decide +kernel
theorem padExact11 : padRow compactOldUnits 11=137099792436123188198433454761627 := by decide +kernel
end Response.SATSign.DotMoment
