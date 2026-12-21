module

public import CriticalQueryTrueResidualSimplePathsLongLayerPhysical
public import TerminalDegreeFiniteMeasureSeries
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory Set TerminalInvariants RemovalProcess BookJointSurvival RemovalTerminalLaw
open BookPrivateCavity BookPrivateCavity.SameM BookSingleSurvival
open Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition PathLayout LongBin
open PreparedWitness PreparedCalibration ConcreteBlocks ContinuousConditioning WitnessMass OffPathEnvelope
open scoped Classical List ENNReal
noncomputable section
universe u
variable {Root : Type u} [Fintype Root] {os : List Offer} {L : ℕ} {g : Graph}

def p3LayoutEvent (X : Layout Root os L) (focus : Root→Finset (HostEdge g))
    (fuel : ℕ) (t : ℝ) : Set (Address Root g os L→ℝ) :=
  {z | (∀ o,z o∈Icc (0:ℝ) 1) ∧
    pathConditions z fuel (rootCall X.r (focus X.r)) t (X.stem++X.left) ∧
    pathConditions z fuel (rootCall X.s (focus X.s)) t (X.stem++X.right)}

theorem p3_word_bucket_measure
    (focus : Root→Finset (HostEdge g)) (fuel : ℕ) (hFuel : fuel≤L+1) (t : ℝ)
    (X : Type*) [DecidableEq X] (W : Finset X) (layer : X→Layout Root os L)
    (E : X→Set (Address Root g os L→ℝ))
    (hE : ∀ i∈W,E i⊆p3LayoutEvent (layer i) focus fuel t)
    (D : ℝ) (hD : 0<D) (a b c : ℕ)
    (hLen : ∀ i∈W,(layer i).stem.length=a ∧ (layer i).left.length=b ∧ (layer i).right.length=c)
    (hCal : ∀ i∈W,SiteCalibrated (layer i) focus D fuel)
    (hRoutes : ∀ i∈W,let Y:=layer i
      (Y.stem++Y.left)∈routes (rootCall (L:=L) Y.r (focus Y.r)) (Y.stem++Y.left).length ∧
      (Y.stem++Y.right)∈routes (rootCall (L:=L) Y.s (focus Y.s)) (Y.stem++Y.right).length)
    (A : Set (Address Root g os L→ℝ)) (hA : A⊆⋃ i : W,E i.val) :
    ((Measure.pi (fun _ : Address Root g os L=>clockMeasure)) A).toReal ≤
      (W.card:ℝ)*((scale D)^3*coeff (2*timeBudget D) a*
        coeff (2*timeBudget D) b*coeff (2*timeBudget D) c) := by
  classical
  let μ := Measure.pi (fun _ : Address Root g os L=>clockMeasure)
  have hC := degree_measure_cover_real μ W A E hA
  refine hC.trans ?_
  have hb (w : X) (hw : w∈W) :
      (μ (E w)).toReal≤(scale D)^3*coeff (2*timeBudget D) a*
        coeff (2*timeBudget D) b*coeff (2*timeBudget D) c := by
    have hW := p3_two_root_layout_mass (layer w) focus fuel hFuel t hD (hCal w hw)
      (hRoutes w hw).1 (hRoutes w hw).2
    change (μ (p3LayoutEvent (layer w) focus fuel t)).toReal≤_ at hW
    have hEn : μ (p3LayoutEvent (layer w) focus fuel t)≠⊤ := measure_ne_top μ _
    have hM := ENNReal.toReal_mono hEn (measure_mono (hE w hw))
    obtain ⟨hA,hB,hC⟩:=hLen w hw
    exact hM.trans (by simpa only [hA,hB,hC] using hW)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hb

end
end JSP960.TerminalDegreeAdaptive.ManySpines

