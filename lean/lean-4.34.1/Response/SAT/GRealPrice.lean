module

public import Response.SAT.GDebit
public import Response.SAT.GUnscale
public import Response.SAT.GRTotal
public import Response.SAT.GSampled
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open Reflection
open ER (Law)
variable {ρ : Law} {ν A : ChannelLaw} {w : Domain → ℝ} {d c : ℝ}

theorem paid {σ : Law} (ha : Calibrated σ A) (hs : safe σ)
    (hr : Regular ρ) (hn : Calibrated ρ ν) (hc : 0 ≤ c)
    (g : Gauge w) (hb : Budget ρ A c w) :
    c*(charge true A (hit (End.full ρ) ν) + charge false A (hit (End.full ρ) ν)) ≤
      gap (End.full ρ) ν := by
  obtain ⟨hu,hu'⟩ := ref_total hr hn
  obtain ⟨hv,hv'⟩ := pay_law ha hs hr hn
  rw [← hu',← hv',← integral_const_mul]
  exact sampled hr (ha.safe hs) hc g hb (fun z => amp z*w (atNode z)) atNode
    (fun z => mul_nonneg (le_max_right _ _) (g.pos _).le) (ref ρ)
    (fun x y => c*pay ρ A x y)
    ((ref_meas ρ).sub (measurable_const.mul (pay_meas ρ A))) hu (hv.const_mul c)
    (unscale hr (ha.safe hs) hc g hb)

theorem moving_price (hd : 0 ≤ d) (hr : Regular ρ) (hn : Calibrated ρ ν)
    (g : Gauge w) (hb : Budget ρ (armPair d ν) (2*d/1.954) w) :
    costSingle d (End.full ρ) ν ν ≤ d*1.954*gap (End.full ρ) ν := by
  have he := paid (hn.arm d) (hr.safe_arm d) hr hn (by positivity) g hb
  rw [Green.single_formula hr hn hn]
  change 2*d^2*(charge true (armPair d ν) (hit (End.full ρ) ν) +
    charge false (armPair d ν) (hit (End.full ρ) ν)) ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left he (show 0 ≤ d*1.954 by positivity))
  exact le_of_eq (by ring)

theorem prices (hd : 0 ≤ d) (hr : Regular ρ) (hn : Calibrated ρ ν)
    (h : Shape.Four ρ) (ht : Green.Tested d ρ)
    (g : Gauge w) (hb : Budget ρ (armPair d ν) (2*d/1.954) w) :
    Prices d (End.full ρ) ν :=
  Green.prices hd hr h ht hn (moving_price hd hr hn g hb)
end Response.SAT.Frame
#print axioms Response.SAT.Frame.moving_price
#print axioms Response.SAT.Frame.prices