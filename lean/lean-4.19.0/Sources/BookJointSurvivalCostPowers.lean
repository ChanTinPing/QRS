module

public import BookJointSurvivalRelativeLimits
@[expose] public section

/-! Uniform polynomial-scale bounds for the closed explicit costs.
These use the actual calibration d=n*p², so the exponential simplex
factor is only a fixed power of 1+2d. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.WitnessMass
open scoped BigOperators

theorem paid_exponential_le_power (n m : ℕ) (p d eta : ℝ)
    (hd : 0 < d) (hcal : d = (n:ℝ)*p^2) (hη₀ : 0 ≤ eta) (hη₁ : eta ≤ 1) :
    Real.exp ((27:ℝ)^3*n*p^2*(m:ℝ)*jointTime d eta) ≤
      (1+2*d)^(2*27^3*m) := by
  have hL : 1 ≤ 1+2*d := by linarith
  have hlog := Real.log_nonneg hL
  have hη : (1+eta)^2 ≤ 4 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-eta by linarith) (show 0 ≤ 3+eta by linarith)]
  have hDen : (2*d) ≠ 0 := by positivity
  have hEq : (27:ℝ)^3*n*p^2*(m:ℝ)*jointTime d eta =
      (27:ℝ)^3*(m:ℝ)*((1+eta)^2/2)*Real.log (1+2*d) := by
    unfold jointTime timeBudget
    rw [mul_assoc ((27:ℝ)^3) (n:ℝ) (p^2),← hcal]
    field_simp
  rw [hEq]
  have hμ : (27:ℝ)^3*(m:ℝ)*((1+eta)^2/2)*Real.log (1+2*d) ≤
      ((2*27^3*m:ℕ):ℝ)*Real.log (1+2*d) := by
    push_cast
    have hm := mul_le_mul_of_nonneg_left (show (1+eta)^2/2 ≤ 2 by linarith) (show 0 ≤ (27:ℝ)^3*m by positivity)
    apply mul_le_mul_of_nonneg_right _ hlog
    convert hm using 1
    ring
  apply Real.exp_le_exp.mpr at hμ
  rw [Real.exp_natCast_mul,Real.exp_log (by positivity)] at hμ
  exact hμ

def normalWidthExp (a : ℕ) : ℕ := 2*(2*a+12)+2
def cappedWidthExp (a : ℕ) : ℕ := 2*(2*a+15)+3

def normalDensityExp (a : ℕ) : ℕ := (8*a+48)+(2*a+12)+(2*27^3*(4*a+24))
def cappedDensityExp (a : ℕ) : ℕ := 4*(2*a+15)+1+2*27^3*(2*(2*a+15))

theorem explicit_normal_cost_power (n r a D : ℕ) (p d eta : ℝ)
    (hp : 0 ≤ p) (hd : 0 < d) (hcal : d = (n:ℝ)*p^2) (hη₀ : 0 ≤ eta) (hη₁ : eta ≤ 1) :
    p*normalExtraFactor n r a D p d eta*(1+2*d)^(2*a+12) ≤
      (27:ℝ)^(2*a+12) * p*(codeWidth r a D)^(normalWidthExp a) * (1+2*d)^(normalDensityExp a) := by
  have hW : 0 ≤ codeWidth r a D := by unfold codeWidth; positivity
  let L := 1+2*d
  have h := paid_exponential_le_power n (4*a+24) p d eta hd hcal hη₀ hη₁
  unfold normalExtraFactor normalWidthExp normalDensityExp
  change p*(_*_*L^(8*a+48)*_)*L^(2*a+12) ≤ _
  calc
    _ ≤ p * ((27:ℝ)^(2*a+12)*(codeWidth r a D)^(2*(2*a+12)+2) *
        L^(8*a+48) * L^(2*27^3*(4*a+24))) * L^(2*a+12) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h (by unfold L; positivity)) hp) (by unfold L; positivity)
    _ = _ := by
      change _ = _ * L^((8*a+48)+(2*a+12)+(2*27^3*(4*a+24)))
      simp only [pow_add]
      ac_rfl

theorem explicit_capped_cost_power (n r a D : ℕ) (p d eta : ℝ)
    (hp : 0 ≤ p) (hd : 0 < d) (hcal : d = (n:ℝ)*p^2) (hη₀ : 0 ≤ eta) (hη₁ : eta ≤ 1) :
    p*capExtraFactor n r a D p d eta*(1+2*d) ≤
      (27:ℝ)^(2*a+15) * p*(codeWidth r a D)^(cappedWidthExp a) * (1+2*d)^(cappedDensityExp a) := by
  have hW : 0 ≤ codeWidth r a D := by unfold codeWidth; positivity
  let L := 1+2*d
  have h := paid_exponential_le_power n (2*(2*a+15)) p d eta hd hcal hη₀ hη₁
  unfold capExtraFactor cappedWidthExp cappedDensityExp
  change p*(_*_*L^(4*(2*a+15))*_)*L ≤ _
  calc
    _ ≤ p * ((27:ℝ)^(2*a+15)*(codeWidth r a D)^(2*(2*a+15)+3) *
        L^(4*(2*a+15)) * L^(2*27^3*(2*(2*a+15)))) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h (by unfold L; positivity)) hp) (by unfold L; positivity)
    _ = _ := by
      change _ = _*L^(4*(2*a+15)+1+2*27^3*(2*(2*a+15)))
      simp only [pow_add,pow_one]
      ac_rfl

end JSP960.BookJointSurvival.Timeline

