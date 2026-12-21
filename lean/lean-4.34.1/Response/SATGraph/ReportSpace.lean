module

public import Response.SATGraph.FiniteImage
public import Response.SATGraph.CenterPanel
public import Mathlib.MeasureTheory.Measure.Prokhorov
@[expose] public section

/-!
# The compact space of calibrated probability-valued reports

Each pair stores two marginals, not a coupling of the left/right
indices. Their simultaneous uses concern one point of this space.
-/

open scoped Classical Topology BoundedContinuousFunction
open Finset Response.ER Response.ER.Probe MeasureTheory
noncomputable section
namespace Response.SATGraph

variable {A : Type} [Fintype A]

abbrev SimplexRow (A : Type) [Fintype A] :=
  {w : A → ℝ // (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1}

namespace SimplexRow

def law (w : SimplexRow A) : Probe.Law A := ⟨w.val,w.property.1,w.property.2⟩
def ofLaw (p : Probe.Law A) : SimplexRow A := ⟨p.w,p.nonneg,p.total⟩

instance compact : CompactSpace (SimplexRow A) := by
  let S : Set (A → ℝ) := {w | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1}
  have hsum : Continuous (fun w : A → ℝ => ∑ i : A, w i) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_apply i
  have hs : IsClosed S :=
    (isClosed_Ici (a := (0 : A → ℝ))).inter (isClosed_eq hsum continuous_const)
  have hc : IsCompact S := by
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a:=(0:A→ℝ)) (b:=(1:A→ℝ))) hs
    exact fun x hx => ⟨hx.1,fun i => max_one (law ⟨x,hx⟩) i⟩
  exact isCompact_iff_compactSpace.mp hc

@[fun_prop] theorem continuous_at (i : A) :
    Continuous (fun w : SimplexRow A => w.val i) :=
  (continuous_apply i).comp continuous_subtypeVal

end SimplexRow

abbrev ReportLaw (A : Type) [Fintype A] := Bool → ProbabilityMeasure (SimplexRow A)

theorem continuous_read {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {v : X → ProbabilityMeasure Y}
    {f : Y → ℝ} (hv : Continuous v) (hf : Continuous f) :
    Continuous fun x => ∫ y, f y ∂(v x : Measure Y) := by
  let g : Y →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hv.continuousAt) g

namespace ReportLaw
open Bipartite.Stage
variable {H : ℕ} [NeZero H] {p : Probe.Law A}

def Bary (p : Probe.Law A) (v : ReportLaw A) :=
  ∀ c a, (∫ y, y.val a ∂(v c : Measure (SimplexRow A))) = p.w a

theorem compact_bary (p : Probe.Law A) :
    IsCompact {v : ReportLaw A | Bary p v} := by
  refine IsClosed.isCompact ?_
  unfold Bary
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun c => isClosed_iInter fun a =>
    isClosed_eq (continuous_read (continuous_apply c) (SimplexRow.continuous_at a)) continuous_const

def ofReports (Y : Reports p H) : ReportLaw A :=
  fun c => (FiniteImage.law (uniform (Fin H))).map fun j => SimplexRow.ofLaw ((Y c).row j)

theorem reports_bary (Y : Reports p H) : Bary p (ofReports Y) := by
  intro c a
  unfold ofReports
  rw [FiniteImage.single _ _ _ (SimplexRow.continuous_at _).measurable]
  exact (Y c).cal a

end ReportLaw
end Response.SATGraph
