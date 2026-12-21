module

public import Response.SAT.GBits
public import Response.SAT.GPaid
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law)
open Reflection (batch hit)
variable {ρ : Law} {ν : ChannelLaw} {d : ℝ}

def tailLaw (d : ℝ) (ν : ChannelLaw) := extra d (bits (hit ν ν))

theorem split_arm (hd : 0 ≤ d) (hr : Regular ρ) (hn : Calibrated ρ ν) :
    paidExcess (armPair d ν) =
      conv (paidPrior (armPrior d ρ)) (paidRoot (tailLaw d ν)) := by
  have hs : SafeArm (hit ν ν) := (hn.push hn avoid_cont avoid_affine).safe hr.avoid_safe
  have := bits_fin hs
  unfold tailLaw
  apply scalar_ext
  intro n
  rw [paid_excess,(pow_char n).product,paid_prior (hn.arm d),paid_root,
    extra_apply hd (rad_char n),bits_rad hs,← Reflection.batch_hit,
    rooted_exp hd,Reflection.batch_moment hd,mul_sub (Real.exp _) (Real.exp _) 1,mul_one,← Real.exp_add]
  rw [show d*(mixed (hit ν ν) 1 n-1)+d*(rooted (hit ν ν) n-mixed (hit ν ν) 1 n) =
    d*(rooted (hit ν ν) n-1) by ring]

theorem tail_total (hd : 0 ≤ d) (hr : Regular ρ) (hn : Calibrated ρ ν) :
    LiveAt (tailLaw d ν) ∧ (tailLaw d ν).real Set.univ = exp (kappa d ν / 2)-1 := by
  have hs : SafeArm (hit ν ν) := (hn.push hn avoid_cont avoid_affine).safe hr.avoid_safe
  have := bits_fin hs
  refine ⟨extra_live (bits_live hs) d,?_⟩
  rw [tailLaw,extra_mass hd,bits_mass,kappa]
  congr 2
  ring
end Response.SAT.Frame
#print axioms Response.SAT.Frame.split_arm
#print axioms Response.SAT.Frame.tail_total