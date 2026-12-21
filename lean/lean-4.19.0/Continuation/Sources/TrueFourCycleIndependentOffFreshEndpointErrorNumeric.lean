module

public import TrueFourCycleIndependentOffFreshDeepFixedMixingPower
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Real
open scoped Classical BigOperators
noncomputable section

def offFreshEndpointCountConst (k : ℕ) : ℝ := 50+2*(k:ℝ)*3^k

/-- Fixed mixed mode, relative row width, and endpoint exclusions
combine into a single finite explicit polynomial. The fixed
constant can be large because it does not grow with N or m. -/
theorem off_fresh_native_endpoint_error_numeric
    (h D q δ : ℝ) (k R m f : ℕ)
    (hh : 0<h) (hδ : 0≤δ) (hf : f≤R+2) (hm : m≤R)
    (hInv : 1/h≤δ) (hMix : D*q^(k+1)≤δ)
    (hSmall : offFreshEndpointCountConst k*((R:ℝ)+2)*δ≤1/2) :
    let θ := 2*(R:ℝ)*δ
    let η := offFreshMixedRelativeError D q δ R k
    let Δ := θ+η+θ*η
    (R:ℝ)*δ≤1/2 ∧ η≤1 ∧ Δ≤1 ∧
      Δ+4*((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)+(f:ℝ))/h≤
        offFreshEndpointCountConst k*((R:ℝ)+2)^2*δ := by
  intro θ η Δ
  let C := offFreshEndpointCountConst k
  have hR0 : 0≤(R:ℝ) := by positivity
  have hClear : 0≤2*(k:ℝ)*3^k := by positivity
  have hC : 50≤C := by
    unfold C offFreshEndpointCountConst
    exact le_add_of_nonneg_right hClear
  have h1 : (R:ℝ)*δ ≤ C*((R:ℝ)+2)*δ := by
    apply mul_le_mul_of_nonneg_right _ hδ
    nlinarith only [hC,hR0,mul_nonneg (sub_nonneg.mpr hC) hR0]
  have hEta : η≤(1+2*(R:ℝ)+2*(k:ℝ)*3^k)*δ := by
    dsimp [η,offFreshMixedRelativeError]
    nlinarith only [hMix]
  have hLinear :
      (1+6*(R:ℝ)+2*(k:ℝ)*3^k)*δ≤ C*((R:ℝ)+2)*δ := by
    apply mul_le_mul_of_nonneg_right _ hδ
    dsimp [C,offFreshEndpointCountConst]
    nlinarith only [hClear,hR0,mul_nonneg hClear hR0]
  have hEtaU : η≤1 := by
    have he : (1+2*(R:ℝ)+2*(k:ℝ)*3^k)*δ≤(1+6*(R:ℝ)+2*(k:ℝ)*3^k)*δ :=
      mul_le_mul_of_nonneg_right (by linarith only [hR0]) hδ
    exact (hEta.trans (he.trans (hLinear.trans hSmall))).trans (by norm_num)
  have hTheta : 0≤θ := by unfold θ; positivity
  have hCross : θ*η≤θ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hEtaU hTheta
  have hDelta : Δ≤(1+6*(R:ℝ)+2*(k:ℝ)*3^k)*δ := by
    dsimp [Δ,θ] at hCross hEta ⊢
    linarith only [hEta,hCross]
  have hδU : Δ≤1 := (hDelta.trans (hLinear.trans hSmall)).trans (by norm_num)
  refine ⟨h1.trans hSmall,hEtaU,hδU,?_⟩
  have hmR : (m:ℝ)≤R := by exact_mod_cast hm
  have hfR : (f:ℝ)≤(R:ℝ)+2 := by exact_mod_cast hf
  have hM0 : 0≤(m:ℝ)+1 := by positivity
  have hF0 : 0≤(f:ℝ) := by positivity
  have hM : 4*((m:ℝ)+1)*((m:ℝ)+1+f)≤4*((R:ℝ)+1)*(2*(R:ℝ)+3) := by
    simp only [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul (by linarith only [hmR]) (by linarith only [hmR,hfR])
      (by linarith only [hM0,hF0]) (by positivity)
  push_cast
  have hLost : 4*((m:ℝ)+1)*((m:ℝ)+1+f)/h≤4*((R:ℝ)+1)*(2*(R:ℝ)+3)*δ := by
    calc
      _ ≤ (4*((R:ℝ)+1)*(2*(R:ℝ)+3))/h := div_le_div_of_nonneg_right hM hh.le
      _ = (4*((R:ℝ)+1)*(2*(R:ℝ)+3))*(1/h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hInv (by positivity)
  refine (add_le_add hDelta hLost).trans ?_
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ hδ
  dsimp [C,offFreshEndpointCountConst]
  nlinarith only [hClear,hR0,sq_nonneg (R:ℝ),mul_nonneg hClear hR0,
    mul_nonneg hClear (sq_nonneg (R:ℝ))]

#print axioms off_fresh_native_endpoint_error_numeric
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
