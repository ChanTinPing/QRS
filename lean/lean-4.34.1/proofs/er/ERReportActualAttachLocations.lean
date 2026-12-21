module

public import Response.ERLower.OfferCap
public import Response.SATGraph.OpenReport
@[expose] public section

/-! At a fixed actual old visible graph (so the hole numbering is
common), the physical attachment and Tables.kernel have the same
joint hidden-old/fresh-word/observed-location law. Not just the same
averaged public offer. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A S I W U : Type} [Fintype A] [Fintype S] [Fintype I] [Fintype W] [Fintype U]
    [Nonempty I] {rev : A → A} {h : ℕ}
    (num : I ↪ S) (words : W → S → A) (old : (x : W) → Pairing rev (words x))
    (exactTable : ∀ x, (onePoolTable (A:=A) num).Exact (old x))
    (fresh : U → Fin h → A)
    (fit : ∀ x u, Nonempty (Pairing.Attachment (old x) (fresh u)))

def realPhysicalLocations (x : W) (u : U) : Probe.Law (Fin h → S) :=
  let _ : Nonempty (Pairing.Attachment (old x) (fresh u)) := fit x u
  push (Probe.uniform (Pairing.Attachment (old x) (fresh u))) (fun a => a.old)

def physicalLocationsFromTable (x : W) (u : U) : Probe.Law (Fin h → S) :=
  push ((onePoolTable (A:=A) num).kernel words (rev ∘ fresh u) x) (fun j => num ∘ j)

omit [Fintype A] [Fintype W] [Fintype U] in
include exactTable in
theorem true_attachment_choice_from_table (x : W) (u : U) :
    realPhysicalLocations words old fresh fit x u = physicalLocationsFromTable (rev := rev) num words fresh x u := by
  let _ := fit x u
  apply law_ext
  intro f
  rw [realPhysicalLocations,physicalLocationsFromTable,avg_push,avg_push]
  exact ((onePoolTable (A:=A) num).rows words x (old x) (exactTable x) (fresh u) f).symm

omit [Fintype A] in
include exactTable in
/-- This equality preserves the fresh word in the joint hidden record,
as needed to read its free port's posterior; it also keeps the old
hidden world as required for the charged posterior drift. -/
theorem joint_true_attachment_locations (prior : Probe.Law W) (priorFresh : Probe.Law U) :
    SATGraph.joint prior (fun x =>
      SATGraph.joint priorFresh (fun u => realPhysicalLocations words old fresh fit x u)) =
    SATGraph.joint prior (fun x =>
      SATGraph.joint priorFresh (fun u => physicalLocationsFromTable (rev := rev) num words fresh x u)) := by
  simp_rw [true_attachment_choice_from_table num words old exactTable fresh fit]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.joint_true_attachment_locations
