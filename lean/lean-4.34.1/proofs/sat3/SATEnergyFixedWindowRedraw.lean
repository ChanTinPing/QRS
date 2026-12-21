module

public import SATEnergyFixedWindowFrame
public import SATEnergyRedrawGarden
@[expose] public section

/-! Both offers must now be proved on this exact independently redrawn
word sampler. No price from the old deterministic table is inherited. -/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn

def newSample {Y : Type} [Fintype Y] (s : Frame Y) : Draw s where
  Tape := RedrawState s.deg s.r s.u
  garden := redrawGarden s.deg s.l s.r s.matchCount

def newDraw : Choose := fun _ s => newSample s

theorem new_realization (h : Redraw.ClockTransport newDraw) (p : Redraw.PriceOffer newDraw) :
    Boundary.Realization 0 := Redraw.realization_of_transport _ h p

#print axioms newDraw
#print axioms new_realization
end Response.SATModel.EnergyBridge.WindowTrace
