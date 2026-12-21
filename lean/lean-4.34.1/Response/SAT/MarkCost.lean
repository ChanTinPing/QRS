module

public import Response.SAT.PlaneModel
public import Response.SAT.Joint
public import Response.SAT.Reveal
public import Response.SAT.FixedEnd
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Green
open Reflection Observation
variable {ρ σ : ER.Law} {A M N : ChannelLaw}

def amount (i : Bool) (z : Scene State) (r : ℝ × ℝ) :=
  let k := planes i z.1
  density z.2.1.2.val z.2.2.2.val k.a k.b k.c k.d r /
    (priors i z.1).eval z.2.1.1.val z.2.2.1.val

theorem charges (i : Bool) (z : Scene State) :
    Integrable (amount i z) samples ∧ (∫ r, amount i z r ∂samples) = load i z := by
  have hh := model_valid z.1.1.2.property z.1.2.2.property i z.2.1.2.property z.2.2.2.property
  refine ⟨hh.1.div_const ((priors i z.1).eval z.2.1.1.val z.2.2.1.val),(hh.bill ((priors i z.1).eval z.2.1.1.val z.2.2.1.val)).trans ?_⟩
  unfold load deltaPair showAt
  simp only [bill_gate]
  rfl

def channelCost (d : ℝ) (N A : ChannelLaw) :=
  let total (i : Bool) := ∫ z, (∫ r, amount i z r ∂samples) ∂draw (coupled A A) N N
  2*d^2*(total true+total false)

theorem representation (d : ℝ) (ha : Calibrated ρ A) (hm : Calibrated σ M)
    (hn : Calibrated σ N) (hr : safe ρ) (hs : safe σ)
    (hb : ∀ᵐ p ∂M.toMeasure, End.bit p.2.val) :
    secondMark d M N A = channelCost d N A := by
  rw [joint d ha hm hn hr hs hb]
  simp only [channelCost,fun i z => (charges i z).2]

theorem full_warning (ρ : ER.Law) :
    ∀ᵐ p ∂(hit (End.full ρ) (End.full ρ)).toMeasure, End.bit p.2.val :=
  End.binary.push avoid_cont End.binary.warn (End.full_bit ρ) (End.full_bit ρ)

theorem pair_formula {ν : ChannelLaw} (hr : Regular ρ) (hn : Calibrated ρ ν) (d : ℝ) :
    costPair d (End.full ρ) ν =
      channelCost d (hit ν ν) (armPair d (End.full ρ)) :=
  representation d ((End.full_cal ρ).arm d)
    ((End.full_cal ρ).push (End.full_cal ρ) avoid_cont avoid_affine)
    (hn.push hn avoid_cont avoid_affine) (hr.safe_arm d) hr.avoid_safe (full_warning ρ)

theorem single_formula {ν ξ : ChannelLaw} (hr : Regular ρ) (hn : Calibrated ρ ν)
    (hx : Calibrated ρ ξ) (d : ℝ) :
    costSingle d (End.full ρ) ν ξ =
      channelCost d (hit (End.full ρ) ν) (armPair d ξ) :=
  representation d (hx.arm d)
    ((End.full_cal ρ).push (End.full_cal ρ) avoid_cont avoid_affine)
    ((End.full_cal ρ).push hn avoid_cont avoid_affine) (hr.safe_arm d) hr.avoid_safe (full_warning ρ)
end Response.SAT.Green
#print axioms Response.SAT.Green.single_formula
#print axioms Response.SAT.Green.pair_formula
