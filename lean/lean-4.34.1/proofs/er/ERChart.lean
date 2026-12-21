module

public import Response.ERLower.QRSColourCompactStationary
public import Mathlib.MeasureTheory.Measure.Prokhorov
@[expose] public section

/-! Compact coordinates of a report. The first coordinate is the
wildcard probability before observing the report, and the remaining
coordinates are the posterior hard-colour probabilities. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

abbrev Hard (k : ℕ) := {x : Fin k → ℝ // (∀ a, 0 ≤ x a) ∧ ∑ a, x a ≤ 1}
abbrev T (k : ℕ) := UnitInterval × Hard k

instance hardCompact : CompactSpace (Hard k) := by
  have eq : {x : Fin k → ℝ | (∀ a, 0 ≤ x a) ∧ ∑ a, x a ≤ 1} =
      (⋂ a : Fin k, {x | 0 ≤ x a}) ∩ {x | ∑ a, x a ≤ 1} := by
    ext x
    simp
  have hc : IsCompact {x : Fin k → ℝ | (∀ a, 0 ≤ x a) ∧ ∑ a, x a ≤ 1} := by
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := 1))
    · rw [eq]
      exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
        (isClosed_le (continuous_finsetSum _ (fun a _ => continuous_apply a)) continuous_const)
    · intro x hx
      exact ⟨hx.1,fun a => (single_le_sum (f:=x) (fun b _ => hx.1 b) (mem_univ a)).trans hx.2⟩
  exact isCompact_iff_compactSpace.mp hc

def u (k : ℕ) : C(T k,UnitInterval) :=
  ⟨fun x => ⟨1-x.1.val,sub_nonneg.mpr x.1.property.2,sub_le_self _ x.1.property.1⟩,
    (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).subtype_mk _⟩

def col (k : ℕ) : ColourFamily (T k) k where
  P a := ⟨fun t => t.2.val a,(continuous_apply a).comp
    (continuous_subtypeVal.comp continuous_snd)⟩
  nn a t := t.2.property.1 a
  sub t := t.2.property.2

def Balanced (P : ER.Law) (μ : ProbabilityMeasure (T k)) :=
  (∀ g : C(UnitInterval,ℝ), (∫ t, g t.1 ∂μ.toMeasure) = ∫ s, g s ∂P.toMeasure) ∧
  ∀ (g : C(UnitInterval,ℝ)) a, (∫ t, g t.1 * t.2.val a ∂μ.toMeasure) =
    ∫ s, g s * ((1-s.val)/(k:ℝ)) ∂P.toMeasure

def star (n : ℕ) (μ : ProbabilityMeasure (T k)) :=
  ∫ y, compactStarRead hk (col k) (u k) n y ∂Measure.pi (fun _ : Fin n => μ.toMeasure)

def value (d : ℝ) (μ : ProbabilityMeasure (T k)) :=
  (∑' n, poissonMass d n * star hk n μ) -
    d/2 * compactEdgeMixed (compactColourKernel hk (col k) (u k)) μ μ

theorem star_bound (n : ℕ) (μ : ProbabilityMeasure (T k)) :
    |star hk n μ| ≤ 2*(4:ℝ)^n := by
  have bd := norm_integral_le_of_norm_le_const
    (μ:=Measure.pi (fun _ : Fin n => μ.toMeasure)) (f:=fun x => compactStarRead hk (col k) (u k) n x)
    (Filter.Eventually.of_forall fun x => ((compactStarRead hk (col k) (u k) n).norm_coe_le_norm x).trans
      (compact_star_envelope hk (col k) (u k) n))
  simpa [star,Real.norm_eq_abs] using bd

theorem star_summable (_hd : 0 < d) :
    Summable (fun n => poissonMass d n * (2*(4:ℝ)^n)) := by
  simpa only [mul_left_comm (2:ℝ)] using ((poisson_pgf d 4).summable.mul_left (2:ℝ))

#print axioms star_bound
#print axioms star_summable
end Response.ERLower.Chart
