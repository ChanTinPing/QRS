module

public import ERPosteriorGap
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public section

/-! Convexity on mixture densities, and the supporting hyperplane for
the concave unnormalized conditional entropy. -/
noncomputable section
namespace Response.ERLower.Information
open Finset MeasureTheory Real Response.ER Response.ER.Probe Response.SATGraph ReportFixed
open scoped Classical Topology

variable {X U : Type} [Fintype X] [TopologicalSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] (μ : Measure U) [IsProbabilityMeasure μ]

theorem cash_avg {f : U → ℝ} (cf : Continuous f) (nn : ∀ u, 0 ≤ f u) :
    cash (∫ u, f u ∂μ) ≤ ∫ u, cash (f u) ∂μ :=
  convexOn_mul_log.map_integral_le continuous_mul_log.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall nn)
    (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_mul_log.comp cf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem missing_tangent {a b : X → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (abscont : ∀ x, a x ≠ 0 → b x ≠ 0) :
    missing a ≤ ∑ x, a x * -log (norm b x) := by
  let r (x) := if a x ≠ 0 then norm b x else 1
  have hr (x) : 0 < r x := by
    unfold r
    split
    · rename_i h
      have pos := (hb x).lt_of_ne (abscont x h).symm
      exact div_pos pos (pos.trans_le (single_le_sum (fun y _ => hb y) (mem_univ x)))
    exact one_pos
  have sub : (∑ x ∈ univ.filter (fun x => a x ≠ 0), r x) ≤ 1 := by
    refine le_trans (b:=∑ x ∈ univ.filter (fun x => a x ≠ 0), norm b x)
      (le_of_eq (sum_congr rfl fun x hx => ite_eq_left (mem_filter.mp hx).2)) ?_
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x _ _ => (norm_range hb x).1)).trans (norm_mass hb)
  refine (missing_upper ha hr).trans (le_trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sum_nonneg fun x _ => ha x) (sub_nonpos.mpr sub))) ?_)
  exact le_of_eq (sum_congr rfl fun x _ => by by_cases h : a x = 0 <;> simp [r,h])

omit [CompactSpace U] [MeasurableSpace U] [BorelSpace U] in
theorem missing_continuous {a : U → X → ℝ} (ca : ∀ x, Continuous (fun u => a u x)) :
    Continuous (fun u => missing (a u)) :=
  (continuous_mul_log.comp (continuous_finsetSum _ fun i _ => ca i)).sub
    (continuous_finsetSum _ fun i _ => continuous_mul_log.comp (ca i))

theorem missing_avg {a : U → X → ℝ} (ca : ∀ x, Continuous (fun u => a u x))
    (nn : ∀ u x, 0 ≤ a u x) :
    (∫ u, missing (a u) ∂μ) ≤ missing (fun x => ∫ u, a u x ∂μ) := by
  let b := fun x => ∫ u, a u x ∂μ
  have hb (x) : 0 ≤ b x := integral_nonneg fun u => nn u x
  have ia (x) := (ca x).integrable_of_hasCompactSupport
    (μ:=μ) (HasCompactSupport.of_compactSpace _)
  have supp : ∀ᵐ u ∂μ, ∀ x, a u x ≠ 0 → b x ≠ 0 := by
    refine ae_all_iff.mpr fun x => ?_
    by_cases h : b x = 0
    · have eq := (integral_eq_zero_iff_of_nonneg (fun u => nn u x) (ia x)).mp h
      exact eq.mono fun _ hz hne => False.elim (hne hz)
    exact Filter.Eventually.of_forall fun _ _ => h
  have ic (x) := (ia x).mul_const (-log (norm b x))
  have im := (missing_continuous ca).integrable_of_hasCompactSupport
    (μ:=μ) (HasCompactSupport.of_compactSpace _)
  refine (integral_mono_ae im (integrable_finsetSum _ (fun x _ => ic x))
    (supp.mono fun u h => missing_tangent (nn u) hb h)).trans_eq ?_
  rw [integral_finsetSum _ (fun x _ => ic x),missing_eq hb]
  simp only [integral_mul_const,b]

#print axioms missing_avg
#print axioms cash_avg
#print axioms missing_tangent
end Response.ERLower.Information
