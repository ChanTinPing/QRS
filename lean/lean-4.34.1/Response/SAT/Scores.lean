module

public import Response.SAT.RealGram
public import Response.SAT.EdgePair
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection
open ER (Law)
variable {ρ : Law} {μ ν : ChannelLaw} {d r k : ℝ}

def penalty (r : ℝ) (μ ν : ChannelLaw) :=
  (r-2/3)*gap μ ν + (r-1/3)*gap ν μ

theorem penalty_series (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (r : ℝ) :
    HasSum (fun i : Index =>
      ((r-2/3)*mixed μ (i.1+2) i.2 + (r-1/3)*mixed ν (i.1+2) i.2) *
      (mixed ν (i.1+2) i.2 - mixed μ (i.1+2) i.2)^2 /
        (((i.1:ℝ)+2)*(i.1+1))) (penalty r μ ν) := by
  apply (((gram (hm.interior hr) (hn.interior hr) hm hn).mul_left (r-2/3)).add
    ((gram (hn.interior hr) (hm.interior hr) hn hm).mul_left (r-1/3))).congr_fun
  intro i
  unfold drift
  ring

theorem stationary_compare (hd : 0 ≤ d) (hr : Regular ρ) (hs : SAT.scalar d ρ = ρ)
    (hm : Calibrated ρ μ) (hn : Calibrated ρ ν)
    (hu : μ = transform d μ) (hv : ν = transform d ν) (h : r ∈ Set.Ioc (0:ℝ) 1)
    (hz : (∫ t in (0:ℝ)..1, line r k t*t) = 0) :
    score d ν - score d μ + 2*d*penalty r μ ν ≤
      (∫ t in (0:ℝ)..1, line r k t)*secondMark d (hit μ μ) (hit ν ν) (armPair d μ) := by
  have he := compare hd hr (calibrated_hit hm hm) (calibrated_hit hn hn) h hz
  rw [batch_hit,batch_hit,at_stationary hr hs hm hn hm hu,at_stationary hr hs hn hn hm hv] at he
  unfold score penalty gap
  rw [show siteEntropy d μ = fee (armPair d μ) (armPair d μ) by rfl,
    show siteEntropy d ν = fee (armPair d ν) (armPair d ν) by rfl,
    edge_cycle μ ν μ,edge_cycle ν μ ν,edge_cycle μ μ ν,edge_cycle ν ν μ]
  linarith only [he]
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.stationary_compare
