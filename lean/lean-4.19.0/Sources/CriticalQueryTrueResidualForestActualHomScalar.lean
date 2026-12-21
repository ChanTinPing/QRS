module

public import CriticalQueryTrueResidualForestActualBranchSupPick
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
noncomputable section

theorem forest_actual_hom_scalar_rate (Z T v ω : ℝ) (b : ℕ)
    (hZ : 0≤Z) (hv : 0≤v) (hω : 0≤ω) (hb : 1≤b)
    (hExpZ : Real.exp Z≤2) (hZT : Real.exp Z*Z≤1/2)
    (hExpT : Real.exp T≤2) (hωb : (b:ℝ)*ω≤1/16) :
    let B := (1+Real.exp Z*Z)*(b:ℝ)*√(2*v)
    let W := (b:ℝ)*v+2*Real.exp Z*(b:ℝ)^2*v
    let M := 4*ω*B
    2*(W+Real.exp T*(B+(b:ℝ)*M)^2)≤40*(b:ℝ)^2*v := by
  dsimp only
  let B := (1+Real.exp Z*Z)*(b:ℝ)*√(2*v)
  let W := (b:ℝ)*v+2*Real.exp Z*(b:ℝ)^2*v
  let M := 4*ω*B
  have hb' : (1:ℝ)≤(b:ℝ) := by exact_mod_cast hb
  have hB : 0≤B := by unfold B; positivity
  have hBup : B≤(3/2:ℝ)*(b:ℝ)*√(2*v) := by
    unfold B
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (Real.sqrt_nonneg _)
  have hM : (b:ℝ)*M≤B/4 := by
    have h := mul_le_mul_of_nonneg_right hωb (show 0≤4*B by positivity)
    unfold M
    nlinarith only [h]
  have hU : B+(b:ℝ)*M≤(15/8:ℝ)*(b:ℝ)*√(2*v) := by
    linarith only [hM,hBup]
  have hU0 : 0≤B+(b:ℝ)*M := by unfold M; positivity
  have hU2 := pow_le_pow_left₀ hU0 hU 2
  have hS : (√(2*v))^2=2*v := Real.sq_sqrt (by positivity)
  have hU3 : (B+(b:ℝ)*M)^2≤(225/32:ℝ)*(b:ℝ)^2*v := by
    calc
      _≤_ := hU2
      _=(225/32:ℝ)*(b:ℝ)^2*(√(2*v))^2/2 := by ring
      _=_ := by rw [hS]; ring
  have hW : W≤5*(b:ℝ)^2*v := by
    unfold W
    have h1 := mul_le_mul_of_nonneg_right hb' (show 0≤(b:ℝ)*v by positivity)
    have h2 := mul_le_mul_of_nonneg_right hExpZ (show 0≤2*(b:ℝ)^2*v by positivity)
    nlinarith only [h1,h2]
  have hQ : Real.exp T*(B+(b:ℝ)*M)^2≤2*((225/32:ℝ)*(b:ℝ)^2*v) :=
    mul_le_mul hExpT hU3 (sq_nonneg _) (by norm_num)
  change 2*(W+Real.exp T*(B+(b:ℝ)*M)^2)≤_
  nlinarith only [hW,hQ,show 0≤(b:ℝ)^2*v by positivity]

end
end JSP960.CriticalQuery.Predictable

