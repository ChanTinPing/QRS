module

public import ERResidualCode
public import ERResidualOffer
@[expose] public section

/-! The same visible graph always supplies the same uniform physical
hole. The fallback outside the actual hole count is immaterial. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins
variable {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    [Nonempty A] {rev : A → A} {m h H T : ℕ} [NeZero H] [NeZero T]
    {U L : Type} [Fintype U] [Fintype L] (b : SingleStage rev Z₀ Y S m h H)
    (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)



def graphHole (H : ℕ) (G : Graph S) (i : Fin H) : S :=
  if h : Fintype.card (Fin H) = Fintype.card {x : S // ∀ z, ¬ G x z} then
    (Fintype.equivOfCardEq h i).val
  else Classical.arbitrary S

def graphDraw (H : ℕ) [NeZero H] (o : PhysicalRecord T Y S A) :=
  push (uniform (Fin H)) (graphHole H o.2.1)

def graphChannel (o : PhysicalRecord T Y S A) (q : Probe.Law Z₀) : Channel A :=
  jointChannel (graphDraw H) (fun _ => q) (fun _ s z => b.words z s) o

omit [NeZero T] [Nonempty A] [NeZero H] in
theorem hole_number (o : obs b T) (i : Fin H) :
    graphHole H (encode b o).2.1 i = (b.holeNumbering o.1 i).val := by
  have eq := Fintype.card_congr (b.holeNumbering o.1)
  change graphHole H o.1.val.2 i = _
  rw [graphHole,dite_eq_left eq]
  rfl

omit [NeZero T] [NeZero H] in
theorem physical_address (o : obs b T) (i : Fin H) :
    push (tapePosterior b u star layout o)
      (fun z => b.words z (graphHole H (encode b o).2.1 i)) = addrLaw b u star layout o i := by
  rw [hole_number]
  apply law_ext
  intro f
  rw [tapePosterior,addrLaw,avg_push,avg_push,avg_push]
  rfl

omit [NeZero T] in
theorem graph_channel (o : obs b T) :
    graphChannel b (encode b o) (tapePosterior b u star layout o) =
      channelAt b u star layout o := by
  apply momentRead_ext
  intro j
  rw [graphChannel,momentRead,jointChannel,atoms_read,graphDraw,avg_push,channel_moment]
  apply congrArg (avg (uniform (Fin H)))
  funext i
  dsimp only
  rw [physical_address]

#print axioms graph_channel
end Response.ERLower.Macro
