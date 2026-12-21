module

public import ERBandView
@[expose] public section

/-! A pin asks whether one physical port has a specified label. The
null transcript covers the empty initial pool. At positive sizes
all questions have exactly the physical query distribution. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l n : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k) (rev : A → A) (h : ℕ)

abbrev Message (l : ℕ) (A : Type) (n t : ℕ) :=
  Option (Window.Transcript (Slots (n*B l) × A) t)

def askPorts (t : ℕ) (w : History l A k n h) : Probe.Law (Message l A n t) :=
  if _ : Nonempty (Slots (n*B l) × A) then
    push (pins (uniform (Slots (n*B l) × A))
      (Tables.colour (fun x : History l A k n h => labels x.1)) t w) some
  else SATGraph.atom none

def pinKernel (n t : ℕ) (w : History l A k n h) :=
  wire (visibleGraph rev h) (fun x _ => askPorts h t x) w

def publicPins : Pins (Z l) (B l) h where
  Y := Message l A
  finite _ _ := inferInstance
  sample n t v := SATGraph.mix (SATGraph.posterior (originalPrefix hd π h n)
    (visibleGraph rev h) v) (askPorts h t)

theorem pinned_view (n t : ℕ) :
    SATGraph.mix (originalPrefix hd π h n) (pinKernel rev h n t) =
      withPins (tag hd l) (starStage hd π rev h) (publicPins hd π rev h) n t := by
  unfold pinKernel withPins
  rw [wire_law,prefix_view]
  rfl

#print axioms pinned_view
end Response.ERLower.Macro
