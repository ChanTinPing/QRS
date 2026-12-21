module

public import Response.SAT.FixedEnd
public import Response.SAT.Reveal
public import Response.SATModel.Strict
@[expose] public section
noncomputable section
namespace Response.SAT.End
open ER (Law)
open SATModel (ZeroAt)
open SATModel.Upper (trial vertex_integral edge_integral)
variable {ρ : Law} {b : ℝ} {ν : ChannelLaw}

theorem full_trial (hr : Regular ρ) (hb : 0 ≤ b) :
    score (3*b/2) (full ρ) = trial b ρ := by
  rw [score,site_full,edge_full,trial,vertex_integral hr (by positivity),edge_integral hr]
  ring

theorem full_zero (h : ZeroAt b ρ) : score (3*b/2) (full ρ) = 0 :=
  (full_trial h.regular h.nonneg).trans h.score

theorem reveal_at_zero (h : ZeroAt b ρ) (hh : Shape.Four ρ)
    (hn : Calibrated ρ ν) (hv : ν = transform (3*b/2) ν) (hb : 0.368 ≤ mixed ν 2 0)
    (hp : Reflection.Prices (3*b/2) (full ρ) ν) :
    score (3*b/2) ν ≤ -0.00012*(3*b/2)*gap (full ρ) ν := by
  have hd : 0 ≤ 3*b/2 := by have := h.nonneg; positivity
  have he := Reflection.reveal_bound hd h.regular h.stationary (full_cal ρ) hn
    (full_fixed h.regular h.stationary) hv hh (full_reveals ρ) hb hp
  rwa [full_zero h,sub_zero] at he
end Response.SAT.End
#print axioms Response.SAT.End.reveal_at_zero
