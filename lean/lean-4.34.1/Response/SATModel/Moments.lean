module

public import Response.SATModel.Orbit
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.Weierstrass
@[expose] public section

/-!
# The scalar law is determined by ordinary powers

This supplies the measure-level conclusion after a contraction or a
compound Poisson calculation carried out on scalar moments.
-/

noncomputable section
namespace Response.SATModel
open MeasureTheory Real
open ER (Law UnitInterval)
open scoped Topology

theorem moment_ext {P Q : Law} (he : ∀ j, moment P j = moment Q j) : P = Q := by
  have hpol (p : Polynomial ℝ) :
      (∫ x, p.eval x.val ∂P.toMeasure) = ∫ x, p.eval x.val ∂Q.toMeasure := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hi (v : Polynomial ℝ) (μ : Law) :
          Integrable (fun x => v.eval x.val) μ.toMeasure :=
        SAT.compact_int (v.continuous.comp continuous_subtypeVal)
      simp only [Polynomial.eval_add]
      rw [integral_add (hi p P) (hi q P),integral_add (hi p Q) (hi q Q),hp,hq]
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      rw [integral_const_mul,integral_const_mul]
      exact congrArg (a * ·) (he n)
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  suffices h : |(∫ x, f x ∂P.toMeasure) - ∫ x, f x ∂Q.toMeasure| ≤ 0 by
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f.toContinuousMap (ε/2) (by positivity)
  have ha (μ : Law) : |(∫ x, p.eval x.val ∂μ.toMeasure) - ∫ x, f x ∂μ.toMeasure| ≤ ε/2 := by
    have hint : Integrable (fun x => p.eval x.val) μ.toMeasure :=
      SAT.compact_int (p.continuous.comp continuous_subtypeVal)
    rw [← integral_sub hint
      (SAT.compact_int f.continuous),← Real.norm_eq_abs]
    have hb : ∀ᵐ x ∂μ.toMeasure, ‖p.eval x.val - f x‖ ≤ ε/2 := by
      filter_upwards with x
      exact ((p.toContinuousMapOn (Set.Icc (0:ℝ) 1) -
        f.toContinuousMap).norm_coe_le_norm x).trans hp.le
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb
  have h1 := abs_le.mp (ha P)
  have h2 := abs_le.mp (ha Q)
  rw [abs_le]
  constructor <;> linarith only [hpol p,h1.1,h1.2,h2.1,h2.2]

theorem moment_embedding : Topology.IsClosedEmbedding moment :=
  (continuous_pi (fun i => continuous_moment i)).isClosedEmbedding
    (fun _ _ h => moment_ext (congrFun h))

theorem moment_tendsto {ι : Type*} {f : ι → Law} {l : Filter ι} {P : Law} :
    Filter.Tendsto f l (𝓝 P) ↔ ∀ j, Filter.Tendsto (fun i => moment (f i) j) l (𝓝 (moment P j)) := by
  rw [moment_embedding.isEmbedding.tendsto_nhds_iff]
  exact tendsto_pi_nhds

#print axioms moment_tendsto
end Response.SATModel
