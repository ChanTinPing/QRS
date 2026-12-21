module

public import SATEnergyBridge
public import Response.SATGraph.Extract
@[expose] public section

/-!
# Lift the actual PaperFactory readKernel to its exact hidden matching

The entropy comparison uses the unconditioned public mark law. Thus it
would be incorrect to supply a globally accepted matching law as its
repair witness. Retain the genuine unconditioned word, request tape and
uniform physical pairing even on exceptional requests. On fitted tapes
the read graph really displays those edges; otherwise the implementation's
existing arbitrary read-graph fallback is retained and charged.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Pins Response.SATGraph
open Response.SATGraph.Bipartite

variable {A W Y I : Type} [Fintype A] [Fintype W] [Fintype Y] [Fintype I]

abbrev BaseTape (W A : Type) (k : ℕ) := W × (Fin k → A)

abbrev PhysicalPool (left right : W → I → A) {k : ℕ} (z : BaseTape W A k) :=
  Pairing.Pool Bipartite.flip (col (left z.1) (right z.1))
    (((deck (left z.1) (right z.1)).deal (pile z.2) (compatible _ _)).stock)

abbrev BasePhysical (left right : W → I → A) (k : ℕ) := Σ z : BaseTape W A k, PhysicalPool left right z

def physicalBaseLaw (left right : W → I → A) (q : Probe.Law W) (p : Probe.Law A) (k : ℕ) :
    Probe.Law (BasePhysical left right k) :=
  stacked (sample q p (Fin k)) (fun z => Probe.uniform (PhysicalPool left right z))

def physicalBaseGraph (left right : W → I → A) {k h : ℕ}
    [Nonempty (OpenGraph I h)] (w : BasePhysical left right k) : OpenGraph I h :=
  interpret h (Bipartite.visible (left w.1.1) (right w.1.1) w.2.val)

theorem physicalBase_joint (left right : W → I → A) (q : Probe.Law W) (p : Probe.Law A)
    (tag : W → Y) (k h : ℕ) [Nonempty (OpenGraph I h)] :
    Response.SATGraph.push (physicalBaseLaw left right q p k)
      (fun w => (tag w.1.1,physicalBaseGraph left right (h := h) w)) =
      Response.SATGraph.joint (Response.SATGraph.push q tag) (readKernel left right q p tag k h) := by
  apply Response.SATGraph.law_ext
  intro f
  rw [readKernel,expose,Response.SATGraph.avg_push,physicalBaseLaw,avg_stacked]
  simp only [physicalBaseGraph,baseGraph,screen,Response.SATGraph.avg_push,
    Response.SATGraph.avg_mix,sample,Response.SATGraph.avg_joint]

omit [Fintype Y] [Fintype W] in
theorem physicalBase_fitted (left right : W → I → A) (k h : ℕ)
    [Nonempty (OpenGraph I h)] (hk : Fintype.card I = k+h) (w : BasePhysical left right k)
    (hw : fit left right w.1) :
    exhibit (physicalBaseGraph left right (h := h) w) =
      Bipartite.visible (left w.1.1) (right w.1.1) w.2.val :=
  fitted _ _ w.2.val w.1.2 w.2.property hw (by simpa using hk)

omit [Fintype Y] in
theorem physicalBase_bad (left right : W → I → A) (q : Probe.Law W) (p : Probe.Law A) (k : ℕ) :
    Probe.avg (physicalBaseLaw left right q p k) (fun w => if fit left right w.1 then 0 else 1) =
      bad (sample q p (Fin k)) (fit left right) := by
  unfold physicalBaseLaw
  rw [avg_stacked]
  rw [bad,← Pins.opposite]
  apply congrArg (Probe.avg (sample q p (Fin k)))
  funext w
  by_cases hw : fit left right w <;> simp [keep,Pins.flip,hw]


omit [Fintype Y] in
/-- Failed tapes are paid once under the actual unconditioned sampler,
without conditioning public tags or silently replacing the read graph. -/
theorem physicalBase_charge_bad (left right : W → I → A) (q : Probe.Law W) (p : Probe.Law A)
    (k : ℕ) (f g : BasePhysical left right k → ℝ)
    (hf : ∀ w, f w ≤ 1) (hg : ∀ w, 0 ≤ g w)
    (hgood : ∀ w, fit left right w.1 → f w ≤ g w) :
    Probe.avg (physicalBaseLaw left right q p k) f ≤
      Probe.avg (physicalBaseLaw left right q p k) g +
        bad (sample q p (Fin k)) (fit left right) := by
  rw [← physicalBase_bad, ← Probe.add]
  apply Probe.mono
  intro w
  by_cases h : fit left right w.1
  · simpa only [h,ite_true,add_zero] using hgood w h
  · simpa only [h,ite_false] using (hf w).trans (le_add_of_nonneg_left (hg w))

#print axioms physicalBase_charge_bad

#print axioms physicalBase_joint
#print axioms physicalBase_fitted
#print axioms physicalBase_bad
end Response.SATModel.EnergyBridge
