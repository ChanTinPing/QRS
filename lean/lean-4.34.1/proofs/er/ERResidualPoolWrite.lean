module

public import ERResidualOneRead
@[expose] public section

/-! Use one conditional read for a given old pairing and a complete fresh word. -/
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

open Response.SATGraph.Pairing Response.Observation
variable {l k : ℕ} {d : ℝ}


variable {S Y J : Type} [Fintype S] [Nonempty A] {rev : A → A}
    {t n : ℕ} (R : Finset S) (r : S) (hr : r ∈ R) (e : Fin t ≃ SiblingSlots R r)
    {root : J} (order : Fin t ≃ OtherPorts root)
    [Nonempty (OldSlots R)] (T : ℕ) [NeZero T]
    (F : PhysicalRecord T Y S A × (S → A) → ℝ)

local instance (priority := high) poolDec (s : Finset S) : DecidableEq (OldSlots s) :=
  Classical.typeDecidableEq _

variable {Z₀ : Type} [Fintype Z₀] {h H : ℕ}
    (b : SingleStage rev Z₀ Y S (n+t) h H)
    (V : Z₀ → Prop) (a : ℝ) (hH : 0 < H)
    (safe : bad (prefixLaw (after b.q (keep V)) b.requests n)
        (oldBandEvent (rev:=rev) R b.words b.requests a) < 1)
    (fit : ∀ x : Z₀ × (Fin n → A),
        oldBandEvent (rev:=rev) R b.words b.requests a x →
        ∀ s, orbitDemand rev (requestCensus rev x.2) s ≤ slotCount (keptWord R (b.words x.1)) s)

set_option maxHeartbeats 700000

theorem pool_write [Fintype J] [DecidableEq J] (μ : Z₀ → Probe.Law (J → A)) :
    let u := trueShortOldStage b R r hr e V a hH safe fit
    let q := prefixLaw (after b.q (keep V)) b.requests n
    let E := oldBandEvent (rev:=rev) R b.words b.requests a
    avg u.original (fun x => avg (μ (u.raw x))
      (oneRead R r hr e order T F (u.label (u.raw x)) (u.tags x) (u.state x))) =
    avg (after q (keep E)) (fun x => avg (μ x.1)
      (pooledRead R r hr e order T F rev (keptWord R (b.words x.1)) x.2 (b.label x.1))) := by
  dsimp only
  refine (old_stage_original_write_actual b R r hr e V a hH safe fit
    (fun z P => avg (μ z.val.1)
      (oneRead R r hr e order T F (b.label z.val.1) (keptWord R (b.words z.val.1)) P))).trans ?_
  rw [← avg_select safe]
  apply congrArg (avg (select _ _ safe))
  funext z
  let _ := actualOldUniformPool_nonempty b R r hr e V a hH safe fit z
  rw [Probe.swap]
  apply congrArg (avg (μ z.val.1))
  funext v
  exact (pooledRead_eq R r hr e order T F (rev:=rev) (keptWord R (b.words z.val.1))
    z.val.2 (b.label z.val.1) v).symm

#print axioms pool_write
end Response.ERLower.Macro
