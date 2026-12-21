module

public import Response.SAT.Fee
public import Mathlib.Analysis.Normed.Group.FunctionSeries
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law)
open Observation

def billSum (d : ℝ) (μ : ChannelLaw) := seriesFee (armPair d μ) (armPair d μ)

variable {ρ : Law} {μ ν : ChannelLaw} {d : ℝ}

theorem Calibrated.along (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (t : ℝ) :
    Calibrated ρ (along μ ν t) := hm.mix hn _

theorem site_total (hr : Regular ρ) (hm : Calibrated ρ μ) (d : ℝ) :
    HasSum (siteTerm d μ) (billSum d μ) :=
  series_total ((hm.arm d).safe (hr.safe_arm d)) _

theorem offset_site (hr : Regular ρ) (hm : Calibrated ρ μ) (d : ℝ) :
    siteEntropy d μ = billSum d μ + baseline (armPrior d ρ) (armPrior d ρ) := by
  have h := fee_offset (hm.arm d) (hm.arm d) (hr.safe_arm d) (hr.safe_arm d)
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

theorem site_cont (hd : 0 ≤ d) (hr : Regular ρ) :
    ContinuousOn (siteEntropy d) {μ | Calibrated ρ μ} := by
  have hf := continuousOn_tsum (s := {μ | Calibrated ρ μ})
    (f := fun i μ => siteTerm d μ i) (fun i => (siteTerm_cont hd i).continuousOn)
    (hr.safe_arm d).cover_sum.summable (by
      intro i μ hm
      obtain ⟨hl,hu⟩ := partial_bounds ((show Calibrated ρ μ from hm).arm d) (armPair d μ) i
      exact (Real.norm_of_nonneg hl).le.trans hu)
  apply (hf.add (continuousOn_const (c := baseline (armPrior d ρ) (armPrior d ρ)))).congr
  intro μ hm
  exact (offset_site hr hm d).trans (congrArg (· + baseline (armPrior d ρ) (armPrior d ρ))
    (site_total hr hm d).tsum_eq.symm)

theorem extended_fee (hr : Regular ρ) (hm : Calibrated ρ μ)
    (hn : Calibrated ρ ν) (d : ℝ) :
    fee (armPair d μ) (added d μ ν) - seriesFee (armPair d μ) (added d μ ν) =
      baseline (armPrior d ρ) (pushScalar mult_cont (armPrior d ρ)
        (pushScalar avoid_cont ρ ρ)) :=
  fee_offset (hm.arm d) ((hm.arm d).push (hm.push hn avoid_cont avoid_affine)
    mult_cont mult_affine) (hr.safe_arm d) ((hr.safe_arm d).mult_push hr.avoid_safe)

theorem site_right (hd : 0 ≤ d) (hr : Regular ρ) (hm : Calibrated ρ μ)
    (hn : Calibrated ρ ν) :
    HasDerivWithinAt (fun t => siteEntropy d (along μ ν t))
      (4*d*(fee (armPair d μ) (added d μ ν) - fee (armPair d μ) (added d μ μ))) (Set.Ioi 0) 0 := by
  have he : HasSum (fun i => marginal d (along μ ν 0) μ ν i)
      (4*d*(fee (armPair d μ) (added d μ ν) - fee (armPair d μ) (added d μ μ))) := by
    have ha := (hm.arm d).safe (hr.safe_arm d)
    have hh := ((series_total ha (added d μ ν)).sub (series_total ha (added d μ μ))).mul_left (4*d)
    rw [show fee (armPair d μ) (added d μ ν) - fee (armPair d μ) (added d μ μ) =
        seriesFee (armPair d μ) (added d μ ν) - seriesFee (armPair d μ) (added d μ μ)
      by linarith only [extended_fee hr hm hn d,extended_fee hr hm hm d]]
    simpa only [along_zero,marginal] using! hh
  have hx := series_right (f := fun i v => siteTerm d (along μ ν v) i)
    (g := fun i v => marginal d (along μ ν v) μ ν i)
    (F := fun v => billSum d (along μ ν v))
    ((hr.safe_arm d).cover_sum.summable.mul_left (4*d))
    (fun i v hv => site_deriv hd μ ν i hv)
    (fun i v _ => marginal_bound hd (hm.along hn v) μ ν i)
    (fun v _ => site_total hr (hm.along hn v) d) he
  simp only [offset_site hr (hm.along hn _) d]
  exact hx.add_const _
end Response.SAT
#print axioms Response.SAT.site_right
