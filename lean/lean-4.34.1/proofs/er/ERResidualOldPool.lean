module

public import ERResidualPoolWrite
public import ERResidualOneActual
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

local instance (priority := high) guardDec (s : Finset S) : DecidableEq (OldSlots s) :=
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

variable [Fintype J] [DecidableEq J] [Fintype Y]
    (v : Z₀ → J → A) (hv : ∀ x, ReadsStar R r e order (b.words x) (v x))

include hv in
theorem old_pool
    (room : ∀ z : ActualShortOldPrefix b R r hr e V a hH safe fit, ∀ s,
      orbitDemand rev (requestCensus rev z.val.2) s +
        demand rev (attachedWord R r (b.words z.val.1)) s ≤ slotCount (keptWord R (b.words z.val.1)) s) :
    let q := prefixLaw (after b.q (keep V)) b.requests n
    let E := oldBandEvent (rev:=rev) R b.words b.requests a
    avg (guardedLetters b T R r hr V a) F =
    avg (after q (keep E)) (fun x =>
      pooledRead R r hr e order T F rev (keptWord R (b.words x.1)) x.2 (b.label x.1) (v x.1)) := by
  let u := trueShortOldStage b R r hr e V a hH safe fit
  let L := oldPinnedStageEmission b R T
  let fallback := fun (x : Z₀) (_ : Counts (RequestOrbit rev)) => L x (blank rev (b.words x))
  have he := actual_guarded_target_from_short_stage b R r hr e V a hH safe fit L fallback room
  have eq := pool_write R r hr e order T F b V a hH safe fit (fun x => atom (v x))
  simp only [avg_atom] at eq
  refine Eq.trans ?_ eq
  rw [guardedLetters,fromTape,avg_push]
  unfold guardedTape
  erw [he,avg_mix]
  apply congrArg (avg u.original)
  funext x
  let y := x.1
  let w := keptWord R (b.words y.val.1)
  let d := attachedWord R r (b.words y.val.1)
  let c := requestCensus rev y.val.2
  let stk := actualStageStock b R r y.val.1 c
  have hk : (fun s => demand rev d s + stk s) = preCutStock w c := exact_pre_stock w d c (room y)
  have hp : (u.state x).stock = (fun s => demand rev d s + stk s) :=
    (old_stage_state_stock b R r hr e V a hH safe fit x).trans hk.symm
  let Q : Pool rev w (fun s => demand rev d s + stk s) := ⟨u.state x,hp⟩
  let _ := (Q.val.has_attachment d).mpr (fun s => by rw [Q.property]; exact Nat.le_add_right _ _)
  unfold actualOldUniformContinuation
  erw [dite_eq_left hp,avg_mix]
  exact one_actual R r hr e order T F b y.val.1 (v y.val.1) (hv y.val.1) stk Q

#print axioms old_pool
end Response.ERLower.Macro
