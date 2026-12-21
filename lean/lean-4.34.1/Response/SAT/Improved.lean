module

public import Response.SAT.Integrated
public import Response.SAT.Sibling
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection
open ER (Law)
variable {ρ : Law} {μ ν : ChannelLaw} {d a b r θ η q : ℝ}

def costPair (d : ℝ) (μ ν : ChannelLaw) :=
  secondMark d (hit μ μ) (hit ν ν) (armPair d μ)

def costSingle (d : ℝ) (μ ν ξ : ChannelLaw) :=
  secondMark d (hit μ μ) (hit μ ν) (armPair d ξ)

theorem Price.stationary (h : Price a b r θ η) (s : ℝ)
    (hd : 0 ≤ d) (hr : Regular ρ) (hs : SAT.scalar d ρ = ρ)
    (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (hu : μ = transform d μ)
    (hv : ν = transform d ν) :
    score d ν - score d μ + 2*d*penalty (1-b) μ ν + 4*s*d*gap μ ν ≤
      a*costPair d μ ν + s^2/r*(θ*costSingle d μ ν μ + η*costSingle d μ ν ν) := by
  have he := h.warning s hd hr (calibrated_hit hm hm) (calibrated_hit hn hn) (calibrated_hit hm hn)
  unfold changeMark at he
  rw [batch_hit,batch_hit,sibling_gap hr hs hm hn hu hv,pair_gap hr hs hm hn hu hv,
    at_stationary hr hs hm hn hm hu] at he
  unfold costPair costSingle score penalty
  unfold gap at he ⊢
  rw [show siteEntropy d μ = fee (armPair d μ) (armPair d μ) by rfl,
    show siteEntropy d ν = fee (armPair d ν) (armPair d ν) by rfl]
  simp only [edge_cycle μ ν μ,edge_cycle ν μ ν,edge_cycle μ μ ν,edge_cycle ν ν μ] at he ⊢
  linarith only [he]

theorem Price.improved (h : Price a b r θ η) (hq : 0 < q)
    (hd : 0 ≤ d) (hr : Regular ρ) (hs : SAT.scalar d ρ = ρ)
    (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (hu : μ = transform d μ)
    (hv : ν = transform d ν)
    (hx : θ*costSingle d μ ν μ + η*costSingle d μ ν ν ≤ d*q*gap μ ν) :
    score d ν - score d μ + 2*d*penalty (1-b) μ ν + (4*r/q)*d*gap μ ν ≤
      a*costPair d μ ν := by
  have hh := h.strict
  have he := (h.stationary (2*r/q) hd hr hs hm hn hu hv).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx
      (show 0 ≤ (2*r/q)^2/r by positivity)))
  have ht : (2*r/q)^2/r*(d*q*gap μ ν) = (4*r/q)*d*gap μ ν := by
    field_simp
    ring
  rw [ht,show 4*(2*r/q)=2*(4*r/q) by ring] at he
  linarith only [he]
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.Price.improved
