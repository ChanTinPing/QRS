module

public import SATEnergyFactoryConditionalMarks
@[expose] public section

/-!
# One empirical marking budget for adaptively selected colours

Choosing a colour after seeing previous owners cannot be paid by a
per-fixed-colour expectation. Sum the finite supported rows before
averaging, or use the pointwise error divided by the minimum positive
weight. We use the former and keep exactly the original tape law.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

-- Allow the fixed finite powers without Lean 4.37.1's exponent warning.
set_option exponentiation.threshold 512

variable {Z A : Type} [Fintype Z] [Fintype A] (color : Z → A)

def markedRowTV (p q : Probe.Law Z) (a : A) : ℝ :=
  (∑ z,|(colorConditional color p a).w z-(colorConditional color q a).w z|)/2

def colorMarkBudget (p q : Probe.Law Z) : ℝ :=
  ∑ a,(if 0<(Response.SATGraph.push q color).w a then markedRowTV color p q a else 0)

theorem markedRowTV_nn (p q : Probe.Law Z) (a : A) : 0≤markedRowTV color p q a := by
  unfold markedRowTV
  positivity

theorem markedRowTV_adaptive_le (p q : Probe.Law Z) (a : A)
    (ha : 0<(Response.SATGraph.push q color).w a) :
    markedRowTV color p q a ≤ colorMarkBudget color p q := by
  unfold colorMarkBudget
  have hh : (if 0<(Response.SATGraph.push q color).w a then markedRowTV color p q a else 0) =
      markedRowTV color p q a := ite_eq_left ha
  rw [← hh]
  apply single_le_sum _ (mem_univ a)
  rintro b _
  split_ifs
  · exact markedRowTV_nn color p q b
  · exact le_rfl

theorem factoryAdaptiveColorBudget {α : ℝ} (F : PaperFactory α) (t : ℕ) [NeZero (t^400)]
    (mark : F.X → Fin (F.u*3) → Z) :
    let q := macroMarkLaw F.sampler.q mark
    Probe.avg (factoryPhysicalLaw F t)
      (fun w => colorMarkBudget color (empiricalMacroMarkLaw (t^400) mark w.1.1) q) ≤
      ∑ a,(if 0<(Response.SATGraph.push q color).w a then
        ((Fintype.card Z:ℝ)/√((t^400:ℕ):ℝ))/(Response.SATGraph.push q color).w a else 0) := by
  dsimp only
  unfold colorMarkBudget
  rw [Probe.avg_sum]
  apply sum_le_sum
  intro a _
  by_cases h : 0<(Response.SATGraph.push (macroMarkLaw F.sampler.q mark) color).w a
  · simp only [ite_eq_left h]
    exact factoryConditionalMarkHist color F t mark a h
  · simp only [ite_eq_right h]
    exact (Probe.avg_const _ _).le

#print axioms markedRowTV_adaptive_le
#print axioms factoryAdaptiveColorBudget
end Response.SATModel.EnergyBridge
