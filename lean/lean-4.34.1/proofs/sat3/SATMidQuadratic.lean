module

public import SATMidSlot
public import SATSelectedNullSpectrum
@[expose] public section

/-! Express the blind-end curvature as a pairing with the actual inserted report. -/

noncomputable section
namespace Response.SATSign.Middle
open MeasureTheory
open ER (Law)
open SAT
open Observation (coeff)
open SATModel.Boundary (regular rate)
local notation "P" => SATModel.Boundary.prior

def read (A B : ChannelLaw) (i : Index) : ℝ :=
  ∫ p, like p * mono (i.1+2) i.2 (send p) ∂coupled A B

def response (A μ ν : ChannelLaw) (i : Index) : ℝ :=
  (read A (extend A ν ν) i + read (extend A ν ν) A i) -
    (read A (extend A μ μ) i + read (extend A μ μ) A i)

variable {ρ σ τ : Law} {A B μ ν : ChannelLaw}

theorem rate_sum (hρ : safe ρ) (hσ : safe σ) (hr : Regular τ)
    (ha : Calibrated ρ A) (hb : Calibrated σ B) (hm : Calibrated τ μ)
    (hn : Calibrated τ ν) (d : ℝ) :
    HasSum (fun i : Index => d * (coeff i.1 * (read A B i + read B A i) *
      (mixed ν (i.1+2) i.2 ^ 2 - mixed μ (i.1+2) i.2 ^ 2)))
      (Reflection.rate d (Reflection.hit μ μ) (Reflection.hit ν ν) A B) := by
  apply (((slot_sum hρ hσ hr ha hb hm hn).add (slot_sum hσ hρ hr hb ha hm hn)).mul_left d).congr_fun
  intro i
  have he : mixed (output ha hb hρ) (i.1+2) i.2 = read A B i :=
    output_mean ha hb hρ (mono_cont _ _).measurable
  have hf : mixed (output hb ha hσ) (i.1+2) i.2 = read B A i :=
    output_mean hb ha hσ (mono_cont _ _).measurable
  rw [he,hf]
  ring

theorem second_sum (hρ : safe ρ) (hr : Regular τ)
    (ha : Calibrated ρ A) (hm : Calibrated τ μ)
    (hn : Calibrated τ ν) (d : ℝ) :
    HasSum (fun i : Index => 2 * d ^ 2 * coeff i.1 *
      (mixed ν (i.1+2) i.2 ^ 2 - mixed μ (i.1+2) i.2 ^ 2) * response A μ ν i)
      (Reflection.secondMark d (Reflection.hit μ μ) (Reflection.hit ν ν) A) := by
  have hx (X : ChannelLaw) (hx : Calibrated τ X) :
      Calibrated (pushScalar mult_cont ρ (pushScalar avoid_cont τ τ)) (extend A X X) :=
    ha.push (hx.push hx avoid_cont avoid_affine) mult_cont mult_affine
  have h := hρ.mult_push hr.avoid_safe
  apply (((rate_sum hρ h hr ha (hx ν hn) hm hn d).sub
    (rate_sum hρ h hr ha (hx μ hm) hm hn d)).mul_left (2*d)).congr_fun
  intro i
  unfold response
  ring

def reply (ν : ChannelLaw) := response (armPair rate (End.blind P)) (End.blind P) ν

/-- The input to the blind-end operator is the actual squared defect. Its
output sums both orientations of the report after a single insertion. -/
theorem blind_cost_sum (hcal : Calibrated P ν) :
    HasSum (fun i : Index => 2 * rate ^ 2 * coeff i.1 * nullSquaredDefect ν i * reply ν i)
      (Reflection.costPair rate (End.blind P) ν) := by
  have h := End.blind_cal P
  apply (second_sum (regular.safe_arm rate) regular (h.arm rate) h hcal rate).congr_fun
  intro i
  rw [End.diag_moment h (End.blind_eq P)]
  rfl

end Response.SATSign.Middle
