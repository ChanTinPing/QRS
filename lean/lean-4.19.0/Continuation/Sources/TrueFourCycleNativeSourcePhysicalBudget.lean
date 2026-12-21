module

public import TrueFourCycleNativeRawSourcePhysicalEnvelope
@[expose] public section

/-! Fixed power choices for the genuine equal/mixed forcing error.
The difference is normalized at the actual accepted cut, and D is
deterministic for this comparison. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.Timeline Filter
open scoped Topology
noncomputable section

theorem native_connected_transfer_budget_four_le {n : ℕ} (hn : 1≤n) :
    nativeConnectedTransferBudget 4 n≤491*(n:ℝ)^(3/4:ℝ) := by
  let X : ℝ := n
  have hx : 1≤X := by dsimp [X]; exact_mod_cast hn
  have h0 : 0<X := by linarith
  have h₁ : X^(-13:ℝ)≤X^(3/4:ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h₂ : X^3*X^(-9/4:ℝ)=X^(3/4:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_add h0]
    norm_num
  have h₃ : X^3*X^(-19:ℝ)≤X^(3/4:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_add h0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h₄ : X^3*X^(-4:ℝ)≤X^(3/4:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_add h0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  change 2*(22*X^(3/4:ℝ)+X^(-13:ℝ)+
    X^3*((59/2:ℝ)*X^(-9/4:ℝ)+7*X^(-19:ℝ)+186*X^(-4:ℝ)))≤491*X^(3/4:ℝ)
  nlinarith only [h₁,h₂,h₃,h₄]

theorem eventually_native_raw_physical_budget_cut :
    ∀ᶠ n : ℕ in atTop,
      nativeConnectedTransferBudget 4 n≤491*(n:ℝ)^(3/4:ℝ) ∧
      Real.sqrt (1+2*lowerCommonD n)*nativeConnectedTransferBudget 4 n≤
        1473*(n:ℝ)^(3/4+sharedCutEta:ℝ) := by
  filter_upwards [native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)] with n hNum hn
  have hB := native_connected_transfer_budget_four_le hn
  refine ⟨hB,?_⟩
  dsimp only at hNum
  let X : ℝ := n
  let η := sharedCutEta
  have hX : 1≤X := by dsimp [X]; exact_mod_cast hn
  have hX0 : 0<X := by linarith
  have he : 0≤η := sharedCutEta_lower_admissible.1.le
  have hN : 1≤X^(2*η) := Real.one_le_rpow hX (by positivity)
  have hUp : 1+2*lowerCommonD n≤9*X^(2*η) := by linarith only [hNum.2.1,hN]
  have hPower : X^(2*η)=(X^η)^2 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hX0.le]
    congr 1
    ring
  have hS : Real.sqrt (1+2*lowerCommonD n)≤3*X^η := by
    calc
      _ ≤ Real.sqrt (9 * X^(2*η)) := Real.sqrt_le_sqrt hUp
      _ = Real.sqrt (9 * (X^η)^2) := by rw [hPower]
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤9),Real.sqrt_sq_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hX0 _)]
        norm_num
  calc
    _ ≤ (3*X^η)*(491*X^(3/4:ℝ)) :=
      mul_le_mul hS hB (by unfold nativeConnectedTransferBudget; positivity) (by positivity)
    _ = _ := by
      change _=1473*X^(3/4+η:ℝ)
      rw [Real.rpow_add hX0]
      ring

end
end JSP960.TrueFourCycle
