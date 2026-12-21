module

public import SATEnergyFactoryMarkedCounts
public import SATEnergyPosteriorPerturbation
@[expose] public section

/-!
# Conditional word-and-position histograms pay only the real label density

The target conditional mark uses the size-biased law of the true color
class. A vanishing empirical class does not introduce any fake
posterior: its experiment may be totalized, while the weighted bound
still holds for every color whose target marginal is positive.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

-- Allow the fixed finite powers without Lean 4.37.1's exponent warning.
set_option exponentiation.threshold 512

section Conditional
variable {Z A : Type} [Fintype Z] [Fintype A] (color : Z → A)

def deterministicMarkColor (z : Z) : Probe.Law A := atom (color z)

def colorConditional (q : Probe.Law Z) (a : A) : Probe.Law Z :=
  posterior q (deterministicMarkColor color) a

theorem fixed_color_row_error (q p : Probe.Law Z) (a : A)
    (ha : 0 < (Response.SATGraph.push q color).w a) :
    (∑ z, |(colorConditional color p a).w z-(colorConditional color q a).w z|)/2 ≤
      (∑ z,|p.w z-q.w z|)/(Response.SATGraph.push q color).w a := by
  let K := deterministicMarkColor color
  have hr : mix q K = Response.SATGraph.push q color := rfl
  have hq : 0 ≤ (mix q K).w a := by rw [hr]; exact ha.le
  have he := weighted_posterior_row_l1 (posterior q K a) (posterior p K a) hq (s:=(mix p K).w a)
  simp only [posterior_cell_weight] at he
  have hc (z : Z) :
      |q.w z*(K z).w a-p.w z*(K z).w a| ≤ |p.w z-q.w z| := by
    rw [← sub_mul,abs_mul,abs_of_nonneg ((K z).nonneg a),abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) (Response.SATGraph.max_one (K z) a)
  have hC := he.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun z _ => hc z)) (by norm_num : (0:ℝ)≤2))
  rw [hr] at hC
  simp only [colorConditional,← show K = deterministicMarkColor color from rfl]
  simp_rw [abs_sub_comm ((posterior p K a).w _) ((posterior q K a).w _)]
  apply (le_div_iff₀ ha).mpr
  linarith

theorem factoryConditionalMarkHist {α : ℝ} (F : PaperFactory α) (t : ℕ) [NeZero (t^400)]
    (mark : F.X → Fin (F.u*3) → Z) (a : A) (ha : 0 <
      (Response.SATGraph.push (macroMarkLaw F.sampler.q mark) color).w a) :
    Probe.avg (factoryPhysicalLaw F t) (fun w => (∑ z,
      |(colorConditional color (empiricalMacroMarkLaw (t^400) mark w.1.1) a).w z-
        (colorConditional color (macroMarkLaw F.sampler.q mark) a).w z|)/2) ≤
      ((Fintype.card Z : ℝ)/√((t^400:ℕ):ℝ))/(Response.SATGraph.push (macroMarkLaw F.sampler.q mark) color).w a := by
  let q := macroMarkLaw F.sampler.q mark
  calc
    _ ≤ Probe.avg (factoryPhysicalLaw F t) (fun w => (∑ z,
        |(empiricalMacroMarkLaw (t^400) mark w.1.1).w z-q.w z|)/(Response.SATGraph.push q color).w a) :=
      Probe.mono _ (fun w => fixed_color_row_error color q (empiricalMacroMarkLaw (t^400) mark w.1.1) a ha)
    _ ≤ _ := by
      simp_rw [div_eq_mul_inv]
      rw [Probe.scale_right]
      exact mul_le_mul_of_nonneg_right (factoryActual_mark_histogram F t mark) (inv_nonneg.mpr ha.le)
end Conditional

#print axioms fixed_color_row_error
#print axioms factoryConditionalMarkHist
end Response.SATModel.EnergyBridge
