module

public import ERResidualPoolWrite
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

local instance (priority := high) freshDec (s : Finset S) : DecidableEq (OldSlots s) :=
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

variable [Fintype J] [DecidableEq J] [Fintype Y] [NeZero (H+t-1)]
    (fresh : Probe.Law (J → A))

theorem fresh_pool
    (room : ∀ x : (trueShortOldStage b R r hr e V a hH safe fit).Hidden,
      ∀ c, t ≤ ((trueShortOldStage b R r hr e V a hH safe fit).state x).stock c) :
    let u := trueShortOldStage b R r hr e V a hH safe fit
    let q := prefixLaw (after b.q (keep V)) b.requests n
    let E := oldBandEvent (rev:=rev) R b.words b.requests a
    avg (restoredJoint R r hr e order u T fresh) F =
    avg (after q (keep E)) (fun x => avg fresh
      (pooledRead R r hr e order T F rev (keptWord R (b.words x.1)) x.2 (b.label x.1))) := by
  let u := trueShortOldStage b R r hr e V a hH safe fit
  dsimp only
  refine (restored_original R r hr e order u T fresh room F).trans ?_
  refine Eq.trans ?_ (pool_write R r hr e order T F b V a hH safe fit (fun _ => fresh))
  apply congrArg (avg u.original)
  funext x
  apply congrArg (avg fresh)
  funext v
  let _ := buffer_attachment (u.state x) (otherWord order v)
    (fun c => by rw [Fintype.card_fin]; exact room x c)
  change _ = oneRead R r hr e order T F (u.label (u.raw x)) (u.tags x) (u.state x) v
  rw [oneRead,attMean_eq]
  apply congrArg (avg _)
  funext att
  rw [actual_word]
  rfl

#print axioms fresh_pool
end Response.ERLower.Macro
