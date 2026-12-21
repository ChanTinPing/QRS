module

public import ERResidualWordPins
public import ERResidualReindex
public import ERReportActualD2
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

local instance (priority := high) readDec (s : Finset S) : DecidableEq (OldSlots s) :=
  Classical.typeDecidableEq _

def oneRead (y : Y) (w : OldSlots R → A) (P : Pairing rev w) (v : J → A) :=
  attMean P (otherWord order v) fun loc =>
    avg (wordPins T w) fun a =>
      F ((y,encodedActualGraph R r hr (P.adj,loc ∘ e.symm),restorePins R a),
        restoreLetters R r hr e order w v)

def pooledRead (rev : A → A) (w : OldSlots R → A) (q : Fin n → A) (y : Y) (v : J → A) :=
  let K := Pool rev w (preCutStock w (requestCensus rev q))
  if p : Nonempty K then
    let _ := p
    avg (uniform K) (fun P => oneRead R r hr e order T F y w P.val v)
  else 0

theorem pooledRead_eq (w : OldSlots R → A) (q : Fin n → A) (y : Y) (v : J → A)
    [Nonempty (Pool rev w (preCutStock w (requestCensus rev q)))] :
    pooledRead R r hr e order T F rev w q y v =
      avg (uniform (Pool rev w (preCutStock w (requestCensus rev q)))) (fun P =>
        oneRead R r hr e order T F y w P.val v) := by
  unfold pooledRead
  dsimp only
  rw [dite_eq_left (by assumption)]

#print axioms pooledRead_eq
end Response.ERLower.Macro
