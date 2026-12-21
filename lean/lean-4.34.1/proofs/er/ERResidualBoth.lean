module

public import ERResidualAddress
public import ERResidualPairs
@[expose] public section

/-! Both sides of the late comparison use a joint law on one
physical output space and the same posterior of the inventory. -/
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
    [Nonempty A] {rev : A → A} {m h H : ℕ} [NeZero H]
    {U L : Type} [Fintype U] [Fintype L] (b : SingleStage rev Z₀ Y S m h H)
    (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)


variable (T : ℕ) [NeZero T] (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ)

def namedRead (s : S) (o : PhysicalRecord T Y S A) (q : Probe.Law Z₀) : ℝ :=
  clippedMonomial a (push q (fun z => b.words z s)).w * g (graphChannel b o q)

def physicalRead (prior : Probe.Law b.Hidden) (f : PhysicalRecord T Y S A → Probe.Law Z₀ → ℝ) :=
  let J := physicalJoint b T prior
  avg (observeJoint J) (fun o => f o (hiddenAfter J o))

theorem read_as_physical (f : PhysicalRecord T Y S A → Probe.Law Z₀ → ℝ) :
    physicalRead b T b.original f =
      avg (obsLaw b u star layout T) (fun o => f (encode b o) (tapePosterior b u star layout o)) :=
  read_physical b u star layout T f

omit [NeZero T] [Fintype Y] [Nonempty A] in
theorem named_average (o : PhysicalRecord T Y S A) (q : Probe.Law Z₀) :
    avg (graphDraw H o) (fun s => namedRead b T a g s o q) =
      momentRead a (graphChannel b o q) * g (graphChannel b o q) := by
  unfold namedRead
  rw [Reverse.avg_right,momentRead,graphChannel,jointChannel,atoms_read]

theorem physical_old :
    oldRead b u star layout T a g =
      physicalRead b T b.original (fun o q => avg (graphDraw H o) (fun s => namedRead b T a g s o q)) := by
  unfold oldRead
  rw [read_as_physical b u star layout]
  apply congrArg (avg _)
  funext o
  rw [named_average,graph_channel,channel_moment]
  rfl

variable {d : ℝ} {l k : ℕ} (hd : 0 < d) (π : Stars l A k)

theorem physical_new :
    newRead b u star layout hd π T a g =
      physicalRead b T b.original (fun o q =>
        let Γ := graphChannel b o q
        updatedTest (socketWeight hd) (macroRaw hd π rev) Γ (clippedMonomial a) * g Γ) := by
  unfold newRead
  rw [read_as_physical b u star layout]
  apply congrArg (avg _)
  funext o
  dsimp only
  rw [graph_channel,update_at,Reverse.avg_right]

#print axioms physical_old
#print axioms physical_new
end Response.ERLower.Macro
