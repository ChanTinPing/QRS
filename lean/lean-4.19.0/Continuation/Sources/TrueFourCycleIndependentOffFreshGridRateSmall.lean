module

public import TrueFourCycleIndependentOffSameCutStoppedGate
public import TrueFourCycleIndependentOffFreshPhysicalPairingRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Filter Set JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology
noncomputable section

/-- Two enhanced moving-width charges and ten tiny power-loss slots
are still below half the physical cutoff exponent. This is the
correct margin for the fresh grid, whose second term has K squared. -/
theorem off_fresh_deep_double_width_five_loss (v : ℝ)
    (hv : v≤offDeepEta/1000) :
    2*(1/(offDeepM:ℝ)-offDeepGamma+5*v)-offDeepEta≤ -offDeepEta/2 := by
  norm_num [offDeepM,offDeepGamma,offDeepEta] at hv ⊢
  linarith

theorem off_fresh_grid_rate_is_small
    (v C : ℝ) (_hv : 0≤v) (hvSmall : v≤offDeepEta/1000) (_hC : 0≤C)
    (K : ℕ→ℝ)
    (hK : ∀ᶠ N : ℕ in atTop,
      0≤K N ∧ K N≤C*(N:ℝ)^(1/(offDeepM:ℝ)-offDeepGamma+5*v)) :
    Tendsto (fun N : ℕ=>((K N/2)*(N:ℝ)^(3/2-2*offDeepEta)+
      (K N)^2*(N:ℝ)^(3/2-offDeepEta))/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  let u := 1/(offDeepM:ℝ)-offDeepGamma+5*v
  have hκ : 0<offDeepEta := by norm_num [offDeepEta]
  have hD : 2*u-offDeepEta≤ -offDeepEta/2 :=
    off_fresh_deep_double_width_five_loss v hvSmall
  have aux (w κ : ℝ) (hp : 0<κ) (hb : 2*w-κ≤ -κ/2) :
      0 < 2*κ-w ∧ 0 < κ-2*w := by
    constructor <;> linarith only [hp,hb]
  obtain ⟨hI,hII⟩ := aux u offDeepEta hκ hD
  have hCast : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hA := ((tendsto_rpow_neg_atTop hI).comp hCast).const_mul (C/2)
  have hB := ((tendsto_rpow_neg_atTop hII).comp hCast).const_mul (C^2)
  have hSum := hA.add hB
  simp only [mul_zero,add_zero] at hSum
  apply squeeze_zero' _ _ hSum
  · filter_upwards [hK] with N hN
    have hKN := hN.1
    positivity
  · filter_upwards [hK,eventually_ge_atTop (1:ℕ)] with N hK' hN
    let x := (N:ℝ)
    have hx : 0<x := by unfold x; exact_mod_cast (show 0<N by omega)
    change ((K N/2)*x^(3/2-2*offDeepEta)+(K N)^2*x^(3/2-offDeepEta))/x^(3/2:ℝ) ≤
      (C/2)*x^(-(2*offDeepEta-u))+C^2*x^(-(offDeepEta-2*u))
    have hA := div_le_div_of_nonneg_right hK'.2 (show (0:ℝ)≤2 by norm_num)
    have hB := pow_le_pow_left₀ hK'.1 hK'.2 2
    calc
      _ ≤ (((C*x^u)/2)*x^(3/2-2*offDeepEta)+(C*x^u)^2*x^(3/2-offDeepEta))/x^(3/2:ℝ) :=
        div_le_div_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_right hA (by positivity))
          (mul_le_mul_of_nonneg_right hB (by positivity))) (by positivity)
      _ = _ := by
        rw [add_div,mul_pow,←Real.rpow_mul_natCast hx.le]
        have he₁ : x^u*x^(3/2-2*offDeepEta)/x^(3/2:ℝ)=x^(-(2*offDeepEta-u)) := by
          rw [←Real.rpow_add hx,←Real.rpow_sub hx]
          congr 1
          ring
        have he₂ : x^(u*(2:ℕ))*x^(3/2-offDeepEta)/x^(3/2:ℝ)=x^(-(offDeepEta-2*u)) := by
          rw [←Real.rpow_add hx,←Real.rpow_sub hx]
          congr 1
          push_cast
          ring
        calc
          _ = C/2*(x^u*x^(3/2-2*offDeepEta)/x^(3/2:ℝ))+
                C^2*(x^(u*(2:ℕ))*x^(3/2-offDeepEta)/x^(3/2:ℝ)) := by ring
          _ = _ := by rw [he₁,he₂]

#print axioms off_fresh_grid_rate_is_small
end
end JSP960.TrueFourCycle
