module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Global supporting planes for the tagged warning cost

One block, with D=0 for j≥4, also handles the half-adjacent row j=2.
An exact sum of squares replaces the Hessian argument. Only the tangent
point and p need bounds; the target q and both D values are arbitrary.
-/
noncomputable section
namespace Response.SATSign.Tagged

def cost (K b p q D : ℝ) : ℝ :=
  0.1416008*p^2 + 2*p*((1-p)*q) + K*((1-p)*q)^2 +
    b*(0.1416008*p+(1-p)*q)/2 + p*D/2 + (500/47)*D^2

def costP (K b p q D : ℝ) : ℝ :=
  2*0.1416008*p + 2*(1-2*p)*q - 2*K*(1-p)*q^2 + b*(0.1416008-q)/2 + D/2

def costQ (K b p q : ℝ) : ℝ :=
  (2*p+2*K*(1-p)*q+b/2)*(1-p)

def costD (p D : ℝ) : ℝ := p/2 + (1000/47)*D

private theorem sos {a a' b : ℝ}
    (ha : 1/12 + 47/8000 ≤ a) (ha' : 12 ≤ a') (hl : -1 ≤ b) (hu : b ≤ 1)
    (u v w : ℝ) :
    0 ≤ a*u^2+2*b*u*v+a'*v^2+u*w/2+(500/47)*w^2 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg u)
  have h₂ := mul_nonneg (sub_nonneg.mpr ha') (sq_nonneg v)
  have h₃ := mul_nonneg (show 0 ≤ 1+b by linarith only [hl]) (sq_nonneg (u+12*v))
  have h₄ := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (u-12*v))
  have h₅ := sq_nonneg (w + (47/2000)*u)
  linarith only [h₁,h₂,h₃,h₄,h₅]

/-- K=4000/141, b=p₂(lower) at j=3, K=1000/47, b=0 later.
D is (1-p₂(upper))*q₂ in the first block, zero in later blocks. -/
theorem cost_tangent {K b p p₀ q₀ : ℝ} (hK : 21 ≤ K) (hK' : K ≤ 29)
    (hb : 0 ≤ b) (hb' : b ≤ 0.18)
    (hp : 0 ≤ p) (hp' : p ≤ 0.18)
    (hr : 0 ≤ p₀) (hr' : p₀ ≤ 0.18)
    (hs : 0 ≤ q₀) (hs' : q₀ ≤ 0.018)
    (q D D₀ : ℝ) :
    cost K b p₀ q₀ D₀ + costP K b p₀ q₀ D₀ * (p-p₀) +
      costQ K b p₀ q₀ * (q-q₀) + costD p₀ D₀ * (D-D₀) ≤ cost K b p q D := by
  have k₀ : 0 ≤ K := by linarith only [hK]
  have h₁ : 1/12 + 47/8000 ≤ 0.1416008 - 2*q₀ + K*q₀^2 := by
    linarith only [hs',mul_nonneg k₀ (sq_nonneg q₀)]
  have h₂ : 12 ≤ K*(1-p)^2 := by
    have hl := mul_nonneg (sub_nonneg.mpr hp') (by linarith only [hp'] : 0 ≤ 1.82-p)
    linarith only [hl,mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg (1-p))]
  have lo := mul_nonneg k₀ hs
  have hi : K*q₀ ≤ 0.522 := by
    linarith only [mul_le_mul hK' hs' hs (by norm_num : (0:ℝ) ≤ 29)]
  have p1 := mul_nonneg (show 0 ≤ 1-p by linarith only [hp'])
    (show 0 ≤ 1-K*q₀ by linarith only [hi])
  have p2 := mul_nonneg (show 0 ≤ 1-p₀ by linarith only [hr']) lo
  let B := (1-p)*(1-K*q₀) - p₀ - K*(1-p₀)*q₀ - b/4
  have h₃ : -1 ≤ B := by
    unfold B
    linarith only [p1,hr',mul_nonneg hr lo,hi,hb']
  have h₄ : B ≤ 1 := by
    unfold B
    linarith only [mul_nonneg (show 0 ≤ 1-p by linarith only [hp']) lo,p2,hp,hr,hb]
  have hsos := sos h₁ h₂ h₃ h₄ (p-p₀) (q-q₀) (D-D₀)
  unfold B at hsos
  unfold cost costP costQ costD
  linarith only [hsos]

#print axioms cost_tangent
end Response.SATSign.Tagged
