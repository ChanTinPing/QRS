module

public import SATDotMiddlePadBase
@[expose] public section
namespace Response.SATSign.DotMoment
set_option maxHeartbeats 0
set_option maxRecDepth 16000
theorem padExact0 : padRow compactOldUnits 0=5434157001489913057552331367461679 := by decide +kernel
theorem padExact1 : padRow compactOldUnits 1=2534904160275160391515273066144124 := by decide +kernel
theorem padExact2 : padRow compactOldUnits 2=1480306141185459902125355552308711 := by decide +kernel
theorem padExact3 : padRow compactOldUnits 3=969520115323577881537202179758726 := by decide +kernel
end Response.SATSign.DotMoment
