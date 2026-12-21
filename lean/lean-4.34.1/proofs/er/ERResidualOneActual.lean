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

local instance (priority := high) litDec (s : Finset S) : DecidableEq (OldSlots s) :=
  Classical.typeDecidableEq _

variable {Z₀ : Type} [Fintype Z₀] [Fintype Y] {h H : ℕ}
   (b : SingleStage rev Z₀ Y S n h H)

set_option maxHeartbeats 640000 in
theorem one_actual (x : Z₀) (v : J → A) (hv : ReadsStar R r e order (b.words x) v)
    (k : A → ℕ) (Q : Pool rev (keptWord R (b.words x))
      (fun s => demand rev (attachedWord R r (b.words x)) s + k s))
    [Nonempty (Attachment Q.val (attachedWord R r (b.words x)))] :
    avg (uniform (Attachment Q.val (attachedWord R r (b.words x)))) (fun att =>
      avg (oldPinnedStageEmission b R T x
        (restoreActualPairing R r hr k (poolEquiv b.hr _ _ k ⟨Q,att⟩))) fun p =>
        F (p.2,b.words p.1)) =
      oneRead R r hr e order T F (b.label x) (keptWord R (b.words x)) Q.val v := by
  let f (loc : SiblingSlots R r → OldSlots R) :=
    avg (wordPins T (keptWord R (b.words x))) fun a =>
      F ((b.label x,encodedActualGraph R r hr (Q.val.adj,loc),restorePins R a),b.words x)
  rw [oneRead,recover_letters R r hr e order _ _ hv]
  refine Eq.trans ?_ (attMean_reindex Q.val (otherWord order v) (attachedWord R r (b.words x))
    e hv.2 f)
  apply congrArg (avg _)
  funext att
  rw [oldPinnedStageEmission,avg_push,old_word,avg_push]
  apply congrArg (avg _)
  funext a
  have eq := actual_old_attachment_restored_read R r hr b.hr k Q att T a (b.label x)
  exact congrArg (fun o => F (o,b.words x)) eq

#print axioms one_actual
end Response.ERLower.Macro
