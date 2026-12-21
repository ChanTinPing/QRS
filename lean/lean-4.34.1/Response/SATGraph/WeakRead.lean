module

public import Response.SATGraph.ReportSpace
@[expose] public section

/-! Integrals on paired report laws agree exactly with the old finite
observation functionals, including arbitrary schedules of both sides. -/

open scoped Classical Topology BoundedContinuousFunction
open Finset Response.ER Response.ER.Probe MeasureTheory
noncomputable section
namespace Response.SATGraph

variable {A : Type} [Fintype A]

open Filter Bipartite.Stage

theorem continuous_by_cost {X : Type} [TopologicalSpace X] {f : X → ℝ}
    (cost : X → X → ℝ)
    (hc : ∀ x, Continuous (fun y => cost y x))
    (hzero : ∀ x, cost x x = 0) (hl : ∀ x y, |f x - f y| ≤ cost x y) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have r : Tendsto (fun y => cost y x) (𝓝 x) (𝓝 0) := by
    rw [← hzero x]
    exact (hc x).continuousAt
  have hn := r.neg
  rw [neg_zero] at hn
  have hz := tendsto_of_tendsto_of_tendsto_of_le_of_le hn r
    (fun y => (abs_le.mp (hl y x)).1) (fun y => (abs_le.mp (hl y x)).2)
  simpa only [ContinuousAt,sub_add_cancel,zero_add] using hz.add (tendsto_const_nhds (x:=f x))

theorem UnitTest.cont_read (f : UnitTest A) : Continuous (fun x : SimplexRow A => f.val x.val) :=
  continuous_by_cost (fun x y : SimplexRow A => ∑ a, |x.val a - y.val a|)
    (fun _ => continuous_finsetSum _ fun a _ =>
      ((SimplexRow.continuous_at a).sub continuous_const).abs)
    (fun _ => by simp) (fun _ _ => f.lip _ _)

variable {I : Type} [Fintype I] {X : Type} [TopologicalSpace X]

theorem continuous_avg (p : Probe.Law I) (f : I → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => avg p (fun i => f i x)) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (hf i)

namespace ReportLaw
variable {H k : ℕ} [NeZero H] {p : Probe.Law A}

def measure (v : ReportLaw A) (s : Fin k → Bool) : ProbabilityMeasure (Fin k → SimplexRow A) :=
  ProbabilityMeasure.pi fun i => v (s i)

def draw (v : ReportLaw A) (s : Fin k → Bool) (f : (Fin k → SimplexRow A) → ℝ) :=
  ∫ xs, f xs ∂(measure v s : Measure (Fin k → SimplexRow A))

theorem continuous_draw (s : Fin k → Bool) {f : (Fin k → SimplexRow A) → ℝ}
    (hf : Continuous f) : Continuous (fun v : ReportLaw A => draw v s f) :=
  continuous_read (ProbabilityMeasure.continuous_pi.comp
    (continuous_pi fun i => continuous_apply (s i))) hf

theorem tuple_read (Y : Reports p H) (s : Fin k → Bool)
    {f : (Fin k → SimplexRow A) → ℝ} (hf : Continuous f) :
    draw (ofReports Y) s f =
      avg (iid (uniform (Fin H)) (Fin k))
        (fun j => f (fun i => SimplexRow.ofLaw ((Y (s i)).row (j i)))) :=
  FiniteImage.tuple (uniform (Fin H)) (fun i j => SimplexRow.ofLaw ((Y (s i)).row j))
    f hf.measurable

def test (v : ReportLaw A) (c : Bool) (f : UnitTest A) :=
  ∫ y, f.val y.val ∂(v c : Measure (SimplexRow A))

theorem continuous_test (c : Bool) (f : UnitTest A) :
    Continuous (fun v : ReportLaw A => test v c f) :=
  continuous_read (continuous_apply c) f.cont_read

theorem test_read (Y : Reports p H) (c : Bool) (f : UnitTest A) :
    test (ofReports Y) c f = (Panel.stat c f).val (Panel.center Y) :=
  FiniteImage.single (uniform (Fin H)) (fun j => SimplexRow.ofLaw ((Y c).row j))
    _ f.cont_read.measurable

end ReportLaw
end Response.SATGraph
