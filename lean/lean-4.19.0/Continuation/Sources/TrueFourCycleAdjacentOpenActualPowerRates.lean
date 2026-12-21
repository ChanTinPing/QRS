module

-- Source-only: the abstract passive/trim rates at the actual accepted integer handoff.
public import TrueFourCycleAdjacentOpenPowerBills
public import TrueFourCycleNativeTerminalRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Topology
noncomputable section

theorem eventually_adjacent_open_actual_cut_scale :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let D := lowerCommonD n
      let p := lowerCommonP n
      1≤N ∧ 0≤p ∧ 0<D ∧ D=N*p^2 ∧
      N^(2*sharedCutEta)≤D ∧ D≤N^(1-2*sharedCutEta) ∧
      D⁻¹≤N^(-sharedCutEta)/Real.sqrt D := by
  have hη := sharedCutEta_lower_admissible.1
  have hUpper := eventual_const_rpow_absorption (c:=4) (a:=2*sharedCutEta)
    (b:=1-2*sharedCutEta) (by norm_num [sharedCutEta])
  filter_upwards [eventually_ge_atTop (12:ℕ),hUpper] with n hn hUpper
  intro N D p
  have hN : 1≤N := by change (1:ℝ)≤(n:ℝ); exact_mod_cast (show 1≤n by omega)
  have hN₀ : 0<N := zero_lt_one.trans_le hN
  have h := integer_cut_polynomial_corridor hη.le (by norm_num [sharedCutEta]) hn
  have hp : 0≤p := (Real.rpow_pos_of_pos hN₀ _).le.trans h.1
  have hLower : N^(2*sharedCutEta)≤D := h.2.2.1
  have hD : 0<D := (Real.rpow_pos_of_pos hN₀ _).trans_le hLower
  have hDUpper : D≤4*N^(2*sharedCutEta) := h.2.2.2.trans_eq
    (congrArg ((4:ℝ)*·) (by
      rw [pow_two,←Real.rpow_add hN₀]
      congr 1
      ring))
  have hSqrt : N^sharedCutEta≤Real.sqrt D := by
    have hS := Real.sqrt_le_sqrt hLower
    rw [Real.sqrt_eq_rpow (N^(2*sharedCutEta)),←Real.rpow_mul hN₀.le,
      show (2*sharedCutEta)*(1/(2:ℝ))=sharedCutEta by ring] at hS
    exact hS
  have hs : 0<Real.sqrt D := Real.sqrt_pos.mpr hD
  have hInv : D⁻¹≤N^(-sharedCutEta)/Real.sqrt D := by
    have hI : (Real.sqrt D)⁻¹≤N^(-sharedCutEta) := by
      rw [Real.rpow_neg hN₀.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hN₀ _) hSqrt
    calc
      D⁻¹=((Real.sqrt D)^2)⁻¹ := congrArg Inv.inv (Real.sq_sqrt hD.le).symm
      _=(Real.sqrt D)⁻¹/Real.sqrt D := by rw [pow_two,mul_inv_rev,div_eq_mul_inv]
      _≤_ := div_le_div_of_nonneg_right hI hs.le
  exact ⟨hN,hp,hD,rfl,hLower,hDUpper.trans hUpper,hInv⟩

theorem eventually_adjacent_open_actual_passive_scale :
    ∀ᶠ n : ℕ in atTop,∀ (c C : ℝ),0≤C → c≤C/Real.sqrt (n:ℝ) →
      (n:ℝ)*lowerCommonP n*((lowerCommonD n)⁻¹+c)≤
        (1+C)*(n:ℝ)^(1/2-sharedCutEta) := by
  filter_upwards [eventually_adjacent_open_actual_cut_scale] with n h
  intro c C hC hc
  rcases h with ⟨hn,hp,hD,hE,hL,hU,_⟩
  exact adjacent_open_target_scale hn hp hD hE hC hc hL hU

#print axioms eventually_adjacent_open_actual_passive_scale
end
end JSP960.TrueFourCycle
