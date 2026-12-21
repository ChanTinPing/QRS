module

public import TrueFourCycleLongInjectiveActualClockNumbers
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real
noncomputable section

/-- The true two-arm calibrated product pays the *actual total*
length. All retained cells simultaneously use one relative clock
error C J X^3 δ. -/
theorem longInjective_actual_clock_cell_rate
    (J k a b : ℕ) (hJ : 1≤J) (hTot : k+1+a+b≤J)
    (X δ : ℝ) (hX : 1≤X) (hδ : 0≤δ)
    (hSmall : 20000*(J:ℝ)*X^3*δ≤1) :
    let ζ := 1200*X^3*δ
    let ρ := 9*X*δ
    let η := 20000*(J:ℝ)*X^3*δ
    0≤ζ ∧ ζ≤1/2 ∧ 0≤ρ ∧ 0≤η ∧ η≤1 ∧
    Real.exp (2*((1+2*(k+1+a+b):ℕ):ℝ)*ζ)-1+2*ρ≤η := by
  intro ζ ρ η
  have hx : 0≤X := zero_le_one.trans hX
  have HJ : (1:ℝ)≤J := by exact_mod_cast hJ
  have hζ : 0≤ζ := by unfold ζ; positivity
  have hρ : 0≤ρ := by unfold ρ; positivity
  have hA : (0:ℝ)≤X^3*δ := by positivity
  have hM := mul_le_mul_of_nonneg_right HJ hA
  have hζ1 : ζ≤1/2 := by unfold ζ; nlinarith only [hSmall,hM]
  have hη : 0≤η := by unfold η; positivity
  refine ⟨hζ,hζ1,hρ,hη,hSmall,?_⟩
  let u := 2*((1+2*(k+1+a+b):ℕ):ℝ)*ζ
  have hU0 : 0≤u := by unfold u; positivity
  have hCnt : ((1+2*(k+1+a+b):ℕ):ℝ)≤3*(J:ℝ) := by
    exact_mod_cast (show 1+2*(k+1+a+b)≤3*J by omega)
  have hU : u≤7200*(J:ℝ)*X^3*δ := by
    have H := mul_le_mul_of_nonneg_right hCnt (show 0≤2*ζ by positivity)
    unfold u ζ at *
    nlinarith only [H]
  have hU1 : |u|≤1 := by rw [abs_of_nonneg hU0]; nlinarith only [hU,hSmall]
  have hExp := Real.abs_exp_sub_one_le hU1
  rw [abs_of_nonneg hU0] at hExp
  have hExp' : Real.exp u-1≤2*u := (le_abs_self _).trans hExp
  have hXpow : X≤X^3 := by
    calc
      X=X^1 := by rw [pow_one]
      _ ≤ _ := pow_le_pow_right₀ hX (by norm_num)
  rw [one_mul] at hM
  have hBill := (mul_le_mul_of_nonneg_right hXpow hδ).trans hM
  change Real.exp u-1+2*ρ≤η
  unfold ρ η
  nlinarith only [hU,hExp',hBill,show 0≤(J:ℝ)*X^3*δ by positivity]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
