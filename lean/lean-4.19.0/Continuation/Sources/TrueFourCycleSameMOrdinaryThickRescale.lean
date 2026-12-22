module

public import TrueFourCycleSameMOrdinaryThickIncidentDrift
@[expose] public section

/-! Source-only exact p⁻⁴ rescaling. The true linear multiplier
1−12/m is compared to (1−3/m)^4 before summing, paying a tiny explicit
affine-grid error rather than importing a guessed transport product. -/
namespace JSP960.TrueFourCycle
open Real
noncomputable section

theorem ordinary_thick_density_multiplier (x : ℝ) (hx : x∈Set.Icc 0 (1/2:ℝ)) :
    |(1-4*x)-(1-x)^4|≤6*x^2 ∧ 0≤1-(1-x)^4 ∧ 1-(1-x)^4≤4*x := by
  have h0 : 0≤x := hx.1
  have h1 : x≤1 := hx.2.trans (by norm_num)
  have h2 : 0≤4*x^3-x^4 := by
    rw [show 4*x^3-x^4=x^3*(4-x) by ring]
    exact mul_nonneg (pow_nonneg h0 _) (by linarith)
  have h3 : 4*x^3-x^4≤6*x^2 := by
    have Ha : x^3≤x^2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg _) h1
    nlinarith only [Ha,pow_nonneg h0 4,sq_nonneg x]
  have hE : (1-4*x)-(1-x)^4=(-6*x^2)+(4*x^3-x^4) := by ring
  have hDown : (1-x)^4≤1 := by
    exact pow_le_one₀ (by linarith) (by linarith)
  refine ⟨abs_le.mpr ?_,by linarith only [hDown],?_⟩
  · rw [hE]
    constructor <;> linarith only [h2,h3,sq_nonneg x]
  · linarith only [hE,h3]

theorem ordinary_thick_step_rescale (x w Z U Y D L : ℝ)
    (hx : x∈Set.Icc 0 (1/2:ℝ)) (hw : 0≤w) (_hY : 0≤Y)
    (hZ : |Z|≤Y) (hU : |U-(1-4*x)*Z|≤D) (hV : |U-Z|≤L) :
    let w' := w/(1-x)^4
    |w'*U-w*Z|≤16*w*(D+6*x^2*Y) ∧ |w'*U-w*Z|≤16*w*(L+4*x*Y) := by
  intro w'
  have hDen : (0:ℝ)<(1-x)^4 := pow_pos (by linarith [hx.2]) _
  have hDenSmall : (1/16:ℝ)≤(1-x)^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) (show (1/2:ℝ)≤1-x by linarith [hx.2]) 4
    norm_num at h
    exact h
  have hw0 : 0≤w' := div_nonneg hw hDen.le
  have hw16 : w'≤16*w := by
    unfold w'
    apply (div_le_iff₀ hDen).mpr
    have H := mul_le_mul_of_nonneg_left hDenSmall (mul_nonneg (by norm_num : (0:ℝ)≤16) hw)
    linarith only [H]
  have hW : w'*((1-x)^4)=w := by unfold w'; exact div_mul_cancel₀ _ hDen.ne'
  obtain ⟨hExact,hPos,hDiff⟩ := ordinary_thick_density_multiplier x hx
  have hMain :
      |U-(1-x)^4*Z|≤D+6*x^2*Y := by
    have hS : U-(1-x)^4*Z=(U-(1-4*x)*Z)+((1-4*x)-(1-x)^4)*Z := by ring
    rw [hS]
    refine (abs_add_le _ _).trans (add_le_add hU ?_)
    rw [abs_mul]
    exact mul_le_mul hExact hZ (abs_nonneg _) (by positivity)
  have hJump : |U-(1-x)^4*Z|≤L+4*x*Y := by
    have hS : U-(1-x)^4*Z=(U-Z)+(1-(1-x)^4)*Z := by ring
    rw [hS]
    refine (abs_add_le _ _).trans (add_le_add hV ?_)
    rw [abs_mul,abs_of_nonneg hPos]
    exact mul_le_mul hDiff hZ (abs_nonneg _) (by linarith [hx.1])
  have hId : |w'*U-w*Z|=w'*|U-(1-x)^4*Z| := by
    calc
      _ = |w'*(U-(1-x)^4*Z)| := congrArg abs (by rw [mul_sub, ←mul_assoc, hW])
      _ = _ := by rw [abs_mul, abs_of_nonneg hw0]
  rw [hId]
  exact ⟨mul_le_mul hw16 hMain (abs_nonneg _) (mul_nonneg (by norm_num) hw),
    mul_le_mul hw16 hJump (abs_nonneg _) (mul_nonneg (by norm_num) hw)⟩

#print axioms ordinary_thick_density_multiplier
#print axioms ordinary_thick_step_rescale
end
end JSP960.TrueFourCycle
