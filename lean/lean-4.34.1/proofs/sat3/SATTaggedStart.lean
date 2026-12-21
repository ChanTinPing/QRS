module

public import SATTaggedLower
@[expose] public section

/-! The first adjacent product uses *both* monotone corner bounds. Any
cross-term not represented on the affine plane has nonnegative sign. -/
noncomputable section
namespace Response.SATSign.Tagged
open Response.SAT Real Set
local notation "refPrior" => Response.SATModel.Boundary.prior

def slope1 (a b s z : ℝ) := 0.1416008*((1+b)*s+a*(2*s-2*z))
def slope2 (a z : ℝ) := 0.1416008*a*z
def origin2 (a E z v l r : ℝ) := 0.1416008*a*(2-2*E+z*(1+v-2*l+r))

set_option maxHeartbeats 800000 in
theorem early_paid {Γ : ChannelLaw} {a b A B l h E e s z v r₀ : ℝ}
    (hw : WarningBox Γ a b A B) (hl : l < h) (hx : r Γ 1 ∈ Icc l h)
    (hE : exp (-l) ≤ E) (he : exp (-h) ≤ e) (hs : s*(h-l) = E-e)
    (ha : a = 1-E) (hz : z ≤ exp (-v)) (hv : 0 ≤ 1-(2*r Γ 1-r Γ 2)+v) :
    origin2 a E z v l r₀ + slope1 a b s z * (r Γ 1-l) + slope2 a z * (r Γ 2-r₀) ≤
      early Γ := by
  have h₁ := exp_chord hl hx hE he hs
  have h₂ := exp_tan (x:=-(2*r Γ 1-r Γ 2)) hz (by linarith only [hv])
  have h₃ : a+s*(r Γ 1-l) ≤ rowP Γ 1 := by rw [row_one,ha];linarith only [h₁]
  have h₄ : 1-2*E+2*s*(r Γ 1-l)+z*(1-(2*r Γ 1-r Γ 2)+v) ≤ rowP Γ 2 := by
    rw [row_two]
    linarith only [h₁,h₂]
  have h₅ := mul_nonneg (sub_nonneg.mpr hw.P₁.1) (sub_nonneg.mpr hw.P₂.1)
  have h₆ := mul_le_mul_of_nonneg_left h₃ (add_nonneg zero_le_one hw.b0)
  have h₇ := mul_le_mul_of_nonneg_left h₄ hw.a0
  unfold origin2 slope1 slope2 early
  linarith only [h₅,h₆,h₇]

theorem start_paid {Γ : ChannelLaw} {a b A B l h E e s z v r₀ m M t : ℝ}
    (hc : Calibrated refPrior Γ) (hM : 0.393 ≤ mixed Γ 2 0)
    (hw : WarningBox Γ a b A B) (hl : l < h) (hx : r Γ 1 ∈ Icc l h)
    (hE : exp (-l) ≤ E) (he : exp (-h) ≤ e) (hs : s*(h-l) = E-e)
    (ha : a = 1-E) (hz : z ≤ exp (-v)) (hv : 0 ≤ 1-(2*r Γ 1-r Γ 2)+v)
    (hm : m^2 ≤ (0.4291990799:ℝ)^2-l/6.40017)
    (hu : M^2 ≤ (0.4291990799:ℝ)^2-h/6.40017)
    (ht : t*(h-l) = M-m) :
    origin2 a E z v l r₀ + m - 0.4291995953 +
      (slope1 a b s z + t)*(r Γ 1-l)+slope2 a z*(r Γ 2-r₀) ≤
        early Γ + mixed Γ 2 0 - priorMean := by
  linarith only [early_paid (r₀:=r₀) hw hl hx hE he hs ha hz hv,mean_bounds.2,
    site_chord hc hM hl hx hm hu ht]

#print axioms start_paid
end Response.SATSign.Tagged