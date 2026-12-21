module

public import SATReverseRowPeak
public import SATReverseBayesDisintegrate
public import SATReverseFixedReadout
public import SATReverseSocketTail
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER

open BayesProof
variable {d : ℕ} {Γ : SignedReports d}

theorem mark_integral (d : ℕ) (s : Bool) (f : Letter d → SignalPort d → ℝ≥0∞) :
    (∫⁻ a, ∫⁻ p,f a p ∂actualDraw s a ∂realSignedSocketIntensity d) =
      ∫⁻ p,f (atPortLabel p) p ∂wordAtDepth d s := by
  let ν := (nativeLiteralWordSides d).law s
  have hw : wordSocketLaw ν = realSignedSocketIntensity d := (nativeLiteralWordSides d).same s
  have hn : IsFiniteMeasure (wordSocketLaw ν) := by rw [hw]; exact realSignedSocketIntensity_finite _
  let _ : IsMarkovKernel (markContinuationKernel ν) := markContinuation_isMarkov _
  let g := fun p : SignedLiteralEdgeReport d × SignalPort d=>f p.1 p.2
  have hg : Measurable g := measurable_of_countable _
  have he := Measure.lintegral_compProd (μ:=wordSocketLaw ν) (κ:=markContinuationKernel ν) hg
  rw [markContinuation_joint,lintegral_map hg (measurable_of_countable _)] at he
  rw [← hw]
  exact he.symm

def screenSum (K : Letter d → ProbabilityMeasure (Output d)) (w : Letter d → ℝ≥0∞) :
    Measure (Output d) :=
  Measure.sum fun j=>(realSignedSocketIntensity d {j} * w j) • (K j : Measure (Output d))

theorem screenSum_apply (K : Letter d → ProbabilityMeasure (Output d)) (w : Letter d → ℝ≥0∞)
    {T : Set (Output d)} (hT : MeasurableSet T) :
    screenSum K w T =
    ∫⁻ a,w a * (K a : Measure (Output d)) T ∂realSignedSocketIntensity d := by
  rw [screenSum,Measure.sum_apply _ hT,lintegral_countable']
  refine tsum_congr fun a=>?_
  rw [_root_.smul_apply,smul_eq_mul]
  ac_rfl

theorem screenSum_ports (h : CountableFixed d Γ) (E : FullReader Γ)
    (w : Letter d → ℝ≥0∞) {T : Set (Output d)} (hT : MeasurableSet T) :
    screenSum (h.reply true) w T = ∫⁻ p,w (atPortLabel p) *
      seatRead Γ true (E.F true) p T ∂wordAtDepth d true := by
  rw [screenSum_apply _ _ hT,←mark_integral d true
    (fun a p=>w a * seatRead Γ true (E.F true) p T)]
  rw [lintegral_countable',lintegral_countable']
  refine tsum_congr fun a=>?_
  by_cases hp : realSignedSocketIntensity d {a} = 0
  · simp [hp]
  have hl : Live a := hp
  rw [h.reply_live _ hl,E.cost _ _ hl.edgeLaw,Measure.sum_apply _ hT,lintegral_countable']
  simp only [_root_.smul_apply,smul_eq_mul,← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_right,seatRead]
  refine tsum_congr fun p=>?_
  ac_rfl

#print axioms screenSum_ports
end Response.SATModel.ReverseReport.Cavity
