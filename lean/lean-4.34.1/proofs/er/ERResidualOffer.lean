module

public import ERResidualTrial
public import Response.ER.Priced
@[expose] public section

/-! Expand the residual in actual finite addresses. The same
physical history supplies both the multiplier and the table of
posteriors. Other slots are sampled independently with replacement. -/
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


def slotVector (o : obs b T) (i : Fin H) : Posterior A :=
  ⟨(addrLaw b u star layout o i).w,(addrLaw b u star layout o i).nonneg,
    (addrLaw b u star layout o i).total⟩

def holeValue (j : A →₀ ℕ) (o : obs b T) :=
  avg (uniform (Fin H)) (fun i => clippedMonomial j (addrLaw b u star layout o i).w)

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (π : Stars l A k)

def requestValue (j : A →₀ ℕ) (o : obs b T) (t : FactoryPort l) :=
  avg (Probe.iid (uniform (Fin H)) (OtherPorts t.2)) (fun x =>
    massTest (macroRaw hd π rev t) (clippedMonomial j)
      (fun i => slotVector b u star layout o (x i)))

def socketLaw (hd : 0 < d) (l : ℕ) : Probe.Law (FactoryPort l) :=
  ⟨socketWeight hd,socketWeight_nonneg hd,socketWeight_total hd⟩

omit [NeZero T] in
theorem update_at (j : A →₀ ℕ) (o : obs b T) :
    updatedTest (socketWeight hd) (macroRaw hd π rev) (channelAt b u star layout o)
      (clippedMonomial j) = avg (socketLaw hd l) (requestValue b u star layout hd π j o) := by
  apply sum_congr rfl
  intro t _
  refine congrArg (socketWeight hd t * ·) ?_
  change (∫ y, massTest (macroRaw hd π rev t) (clippedMonomial j) y ∂Measure.pi
    (fun _ : OtherPorts t.2 => atoms (uniform (Fin H)) (slotVector b u star layout o))) = _
  rw [pi_atoms,atoms_read]
  rfl

theorem residual_offers (j : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ) :
    rawAverage b u star layout T (fun Γ =>
      residual (socketWeight hd) (macroRaw hd π rev) (clippedMonomial j) Γ * g Γ) =
    avg (obsLaw b u star layout T) (fun o =>
      holeValue b u star layout j o * g (channelAt b u star layout o)) -
    avg (obsLaw b u star layout T) (fun o =>
      avg (socketLaw hd l) fun t => requestValue b u star layout hd π j o t *
        g (channelAt b u star layout o)) := by
  rw [←Response.ER.Reverse.avg_sub]
  unfold rawAverage
  apply congrArg (avg _)
  funext o
  let Γ := channelAt b u star layout o
  change (momentRead j Γ - updatedTest (socketWeight hd) (macroRaw hd π rev) Γ
    (clippedMonomial j)) * g Γ = _
  unfold Γ
  rw [channel_moment,update_at,Response.ER.Reverse.avg_right,sub_mul]
  rfl

#print axioms residual_offers
end Response.ERLower.Macro
