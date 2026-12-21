module

public import Response.SAT.Scores
public import Response.SAT.Blocks
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection
open ER (Law)
variable {ρ : Law} {μ ν : ChannelLaw} {d : ℝ}

theorem hit_comm (μ ν : ChannelLaw) : hit μ ν = hit ν μ := by
  apply mixed_ext
  intro i j
  simp only [hit,pair_mixed,mul_comm]

theorem sibling (hr : Regular ρ) (hs : SAT.scalar d ρ = ρ)
    (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (hu : μ = transform d μ) :
    firstMark d (hit μ μ) (hit μ ν) (armPair d μ) =
      2*d*(edge μ μ ν - edge μ μ μ) := by
  have hh := inserted_edge hr hs hm hn
  rw [← hu] at hh
  rw [firstMark,← hh]
  change 2*d*(seriesFee (armPair d μ) (added d μ ν)-seriesFee (armPair d μ) (added d μ μ)) = _
  congr 1
  linarith only [extended_fee hr hm hn d,extended_fee hr hm hm d]

theorem sibling_end (hr : Regular ρ) (hs : SAT.scalar d ρ = ρ)
    (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (hv : ν = transform d ν) :
    firstMark d (hit μ μ) (hit μ ν) (armPair d ν) =
      2*d*(edge ν ν μ - edge ν μ μ) := by
  have hh := sibling hr hs hn hm hv
  rw [hit_comm ν μ] at hh
  have he := at_stationary hr hs hn hn hm hv
  unfold firstMark at *
  linarith only [hh,he]

theorem sibling_gap (hr : Regular ρ) (hs : SAT.scalar d ρ = ρ)
    (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (hu : μ = transform d μ)
    (hv : ν = transform d ν) :
    firstMark d (hit μ μ) (hit μ ν) (armPair d ν) -
    firstMark d (hit μ μ) (hit μ ν) (armPair d μ) = 2*d*gap μ ν := by
  rw [sibling_end hr hs hm hn hv,sibling hr hs hm hn hu,gap,edge_cycle ν ν μ,
    edge_cycle μ ν μ,edge_cycle μ μ ν]
  ring

theorem pair_gap (hr : Regular ρ) (hs : SAT.scalar d ρ = ρ)
    (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (hu : μ = transform d μ)
    (hv : ν = transform d ν) :
    firstMark d (hit μ μ) (hit ν ν) (armPair d ν) -
    firstMark d (hit μ μ) (hit ν ν) (armPair d μ) = 2*d*(gap μ ν + gap ν μ) := by
  rw [at_stationary hr hs hn hn hm hv,at_stationary hr hs hm hn hm hu,gap,gap,
    edge_cycle μ ν μ,edge_cycle ν μ ν,edge_cycle μ μ ν,edge_cycle ν ν μ]
  ring
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.sibling_gap
