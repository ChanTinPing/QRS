module

public import SATReverseEffectiveContinuation
@[expose] public section

/-! One-step untilted replacement costs o(1) under the actual socket
law. The real degree law is retained; truncation is not used here. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

def untiltedBound (d : ℕ) (s : Bool) :=
  (∑' t,signIntensity t) * (if s then actualClauseSocketKL d else actualVariableSocketKL d)

theorem effective_pay_sum (d : ℕ) (s : Bool) :
    (∑' a : SignedLiteralEdgeReport d,(nativeLiteralWordSides d).portMass a *
      klDiv (actualDraw s a) (effectiveDraw s a)) ≤ untiltedBound d s := by
  let g := fun t : LastTriple d => signIntensity t.1 * localBill d s t.2.1 t.2.2
  refine le_trans (lastTriple_pay d _ g (fun a h=>by rw [h,zero_mul])
    (effective_payment s)) ?_
  have he (u : Bool) :
      (∑' j : VariableLabel d × ClauseLabel d,g (u,j)) =
      signIntensity u * (if s then actualClauseSocketKL d else actualVariableSocketKL d) := by
    rw [(_root_.tsum_prod' (α := ENNReal))]
    simp only [g,ENNReal.tsum_mul_left]
    congr 1
    cases s
    · rfl
    · rw [(_root_.tsum_comm (α := ENNReal))]
      rfl
  rw [(_root_.tsum_prod' (α := ENNReal))]
  simp_rw [he]
  rw [ENNReal.tsum_mul_right]
  exact le_rfl

theorem untiltedBound_vanish (s : Bool) : Tendsto (fun d => untiltedBound d s) atTop (𝓝 0) := by
  have hM : (∑' t,signIntensity t)≠∞ := by
    unfold signIntensity
    rw [ENNReal.tsum_mul_left,countableMass_sum,measure_univ,mul_one]
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hc : Tendsto (fun d=>if s then actualClauseSocketKL d else actualVariableSocketKL d)
      atTop (𝓝 0) := by
    cases s
    · exact actualVariableSocketKL_tendsto
    · exact actualClauseSocketKL_tendsto
  simpa only [untiltedBound,mul_zero] using
    ENNReal.Tendsto.const_mul (a:=∑' t,signIntensity t) hc (Or.inr hM)

#print axioms effective_pay_sum
#print axioms untiltedBound_vanish
end Response.SATModel.ReverseReport
