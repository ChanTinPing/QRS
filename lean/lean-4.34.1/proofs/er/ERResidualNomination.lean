module

public import ERResidualRoot
public import ERResidualTyped
public import ERReportFullNomination
@[expose] public section

/-! Decompose a posterior read into the genuine typed nominations
with their actual weights. The same formula transports arbitrary
visible-position-dependent channel tests in the reverse direction. -/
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


variable (T : ℕ) [NeZero T] {D : Type} [Fintype D] (tag : S → Y → D)

def nominated (f : S → D → PhysicalRecord T Y S A → Probe.Law Z₀ → ℝ) :=
  avg (actualNominationLaw b tag) (fun x =>
    physicalRead b T (trulyRootedNomination b tag x.1 x.2) (f x.1 x.2))

include u star layout in
theorem nominated_exact (f : S → D → PhysicalRecord T Y S A → Probe.Law Z₀ → ℝ) :
    nominated b T tag f =
      physicalRead b T b.original (fun o q => avg (graphDraw H o) (fun r => f r (tag r o.1) o q)) := by
  let c := (H:ℝ)/Fintype.card S
  have hc : 0 < c := div_pos (by exact_mod_cast NeZero.pos H) (by positivity)
  apply mul_left_cancel₀ hc.ne'
  have ex : c * nominated b T tag f =
      avg (uniform S) (fun r => ∑ τ, exactNominationWeight b tag r τ *
        physicalRead b T (trulyRootedNomination b tag r τ) (f r τ)) := by
    unfold nominated avg
    rw [Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro r _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro τ _
    change c * (_ / c * _) = _
    rw [← mul_assoc,mul_div_cancel₀ _ hc.ne',mul_assoc]
  rw [ex]
  simp_rw [nomination_read,read_as_physical b u star layout]
  rw [← Probe.scale]
  simp_rw [← Response.SATGraph.avg_sum]
  rw [Probe.swap (uniform S)]
  apply congrArg (avg (obsLaw b u star layout T))
  funext o
  refine Eq.trans ?_ (graph_nomination b o
    (fun r => f r (tag r (encode b o).1) (encode b o) (tapePosterior b u star layout o)))
  apply congrArg (avg (uniform S))
  funext r
  simp

theorem old_nomination (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ) :
    oldRead b u star layout T a g =
      nominated b T tag (fun r _ => namedRead b T a g r) := by
  rw [physical_old,nominated_exact b u star layout]

#print axioms old_nomination
end Response.ERLower.Macro
