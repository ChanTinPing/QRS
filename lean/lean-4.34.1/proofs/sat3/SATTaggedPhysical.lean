module

public import SATTaggedReadouts
@[expose] public section

/-! Three consecutive weighted Poisson moments read from the same cloud. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Real
open Response.SAT
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior

def ratio (a t : ℝ) := exp (-a) * highBluePsi (a-t) / highBluePsi a
def firstGap (a t : ℝ) := 1-ratio a t
def secondGap (a t : ℝ) := 1-ratio a t*(2-exp (t-a))

theorem psi_pos {x : ℝ} (hx : x ≤ 1) : 0 < highBluePsi x := by
  refine lt_of_lt_of_le ?_ (highBluePsi_antitone hx)
  norm_num [highBluePsi]

theorem physical {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hm : 0.393 ≤ mixed Γ 2 0) :
    let a := r Γ 1
    let t := r Γ 2
    let I := sec (w Γ)
    0 < I 0 ∧ I 0 = exp (w Γ 0)*highBluePsi a ∧
    I 0-I 1 = I 0*firstGap a t ∧
    I 0*secondGap a t ≤ (I 0-I 1)-(I 1-I 2) := by
  have hψ : 0 < highBluePsi (r Γ 1) :=
    psi_pos ((rate₁ hc hm).trans (by norm_num))
  have h₀ : sec (w Γ) 0 = exp (w Γ 0) * highBluePsi (r Γ 1) := by
    rw [sec,first_price]
  have h₁ : sec (w Γ) 1 = sec (w Γ) 0 * ratio (r Γ 1) (r Γ 2) := by
    rw [h₀,sec,second_price,ratio]
    rw [show w Γ 1 = w Γ 0 + -(r Γ 1) by linarith only [first_price Γ],exp_add]
    field_simp
  have h₂ : sec (w Γ) 1 * exp (r Γ 2-r Γ 1) ≤ sec (w Γ) 2 := by
    rw [sec,sec,mul_right_comm,← exp_add,
      show w Γ 1+(r Γ 2-r Γ 1) = w Γ 2 by linarith only [second_price Γ]]
    exact mul_le_mul_of_nonneg_left (highBluePsi_antitone (price_mono Γ 1)) (exp_nonneg _)
  refine ⟨by rw [h₀];exact mul_pos (exp_pos _) hψ, h₀, ?_, ?_⟩
  · rw [h₁,firstGap,mul_sub,mul_one]
  · rw [secondGap,mul_sub,mul_one,← mul_assoc,← h₁]
    linarith only [h₂]

#print axioms physical
end Response.SATSign.Tagged