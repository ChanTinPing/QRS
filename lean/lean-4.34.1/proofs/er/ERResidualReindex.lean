module

public import ERResidualAgreement
public import ERReportWholeOldFreshSplit
public import ERReportActualD2
@[expose] public section

/-! Reindex a uniform legal attachment without changing the emitted physical locations. -/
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


variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
    {rev : A → A} {w : X → A} (P : Pairing rev w) (u : U → A) (v : V → A)

def attMean (f : (U → X) → ℝ) :=
  if p : Nonempty (Attachment P u) then
    let _ := p
    avg (uniform (Attachment P u)) fun a => f a.old
  else 0

omit [Fintype A] in
theorem attMean_eq [Nonempty (Attachment P u)] (f : (U → X) → ℝ) :
    attMean P u f = avg (uniform (Attachment P u)) (fun a => f a.old) := by
  rw [attMean,dite_eq_left (by assumption)]

def attEquiv (e : U ≃ V) (h : ∀ i, u i = v (e i)) : Attachment P u ≃ Attachment P v where
  toFun a := {
    old := a.old ∘ e.symm
    inj := a.inj.comp e.symm.injective
    unused := fun j => a.unused _
    label := fun j => by simpa only [h,Equiv.apply_symm_apply,Function.comp_apply] using a.label (e.symm j) }
  invFun a := {
    old := a.old ∘ e
    inj := a.inj.comp e.injective
    unused := fun j => a.unused _
    label := fun j => by rw [h]; exact a.label _ }
  left_inv a := Attachment.ext (fun i => by simp)
  right_inv a := Attachment.ext (fun i => by simp)

omit [Fintype A] in
theorem attMean_reindex (e : U ≃ V) (h : ∀ i, u i = v (e i))
    [Nonempty (Attachment P v)] (f : (V → X) → ℝ) :
    avg (uniform (Attachment P v)) (fun a => f a.old) =
      attMean P u (fun y => f (y ∘ e.symm)) := by
  let E := attEquiv P u v e h
  let _ : Nonempty (Attachment P u) := ⟨E.symm (Classical.arbitrary _)⟩
  rw [attMean_eq]
  symm
  unfold avg
  apply Fintype.sum_equiv E
  intro a
  simp only [Probe.uniform,Fintype.card_congr E]
  rfl

#print axioms attMean_reindex
end Response.ERLower.Macro
