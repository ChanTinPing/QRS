module

public import CriticalQueryActualLateNativeSignedScales
public import CriticalQueryActualLateNativeScalarTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Asymptotics JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

theorem native_sqrt_power_to_population (n : ℕ) (c : ℝ) :
    (√(n:ℝ))^c=(n:ℝ)^(c/2) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

theorem native_critical_log_debts (a η : ℝ) (ha : 0<a) (ha1 : a≤1) (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop,
      let R := √(n:ℝ)
      let ℓ := 8*Real.log (n:ℝ)
      0≤ℓ ∧ ℓ≤R^η ∧ ℓ≤R^a/2 ∧
      ∀ K : ℕ,(K:ℝ)≤R^a →
        (2*((n:ℝ)+1)*((K:ℝ)+1))*Real.exp (-ℓ)≤16*(n:ℝ)^(-6:ℝ) := by
  have hCast := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hL1 := hCast.eventually ((isLittleO_log_rpow_atTop (show 0<η/2 by positivity)).bound
    (show 0<(1/8:ℝ) by norm_num))
  have hL2 := hCast.eventually ((isLittleO_log_rpow_atTop (show 0<a/2 by positivity)).bound
    (show 0<(1/16:ℝ) by norm_num))
  filter_upwards [hL1,hL2,eventually_ge_atTop (1:ℕ)] with n hL1 hL2 hn
  dsimp only
  let R := √(n:ℝ)
  let ℓ := 8*Real.log (n:ℝ)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := zero_lt_one.trans_le hn1
  have hnℓ : 0≤Real.log (n:ℝ) := Real.log_nonneg hn1
  have hR0 : 0<R := Real.sqrt_pos.mpr hn0
  have hR1 : 1≤R := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn1
  have hRS : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hℓ0 : 0≤ℓ := by unfold ℓ; positivity
  have hℓ1 : ℓ≤R^η := by
    have h := hL1
    rw [Real.norm_eq_abs,abs_of_nonneg hnℓ,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hn0.le _)] at h
    unfold ℓ R
    rw [native_sqrt_power_to_population]
    linarith only [h]
  have hℓ2 : ℓ≤R^a/2 := by
    have h := hL2
    rw [Real.norm_eq_abs,abs_of_nonneg hnℓ,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hn0.le _)] at h
    unfold ℓ R
    rw [native_sqrt_power_to_population]
    linarith only [h]
  refine ⟨hℓ0,hℓ1,hℓ2,?_⟩
  intro K hK
  have hK' : (K:ℝ)≤n := hK.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : a≤2)).trans_eq
    (by rw [Real.rpow_two,hRS]))
  have hExp : Real.exp (-ℓ)=(n:ℝ)^(-8:ℝ) := by
    rw [Real.rpow_def_of_pos hn0]
    congr 1
    unfold ℓ
    ring
  rw [hExp]
  have hA := mul_le_mul (show (n:ℝ)+1≤2*n by linarith) (show (K:ℝ)+1≤2*n by linarith)
    (by positivity : 0≤(K:ℝ)+1) (by positivity : (0:ℝ)≤2*n)
  have h := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hn0.le (-8))
  have hB : 2*((n:ℝ)+1)*((K:ℝ)+1)*(n:ℝ)^(-8:ℝ)≤8*((n:ℝ)^2*(n:ℝ)^(-8:ℝ)) := by
    nlinarith only [h]
  refine hB.trans ?_
  rw [←Real.rpow_two,←Real.rpow_add hn0,show (2:ℝ)+(-8)=-6 by norm_num]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hn0.le _)

theorem native_critical_small_roster_and_cap (ξ : ℝ) (hξ : 0<ξ) :
    ∀ᶠ n : ℕ in atTop,
      let B := nativeFIFOCap n ξ
      let C := nativeLateChildCap n 2
      0<C ∧ (B:ℝ)+2≤(n:ℝ)^(2*ξ) ∧ (C:ℝ)+2≤(n:ℝ)^(2*ξ) ∧
      ∀ r p : ℝ,1≤r → r≤2*√(n:ℝ) → 0≤p → r*p≤4 →
        r*Real.exp (r*p*(Real.exp 1-1)-(C:ℝ))≤(√(n:ℝ))^(-3:ℝ) := by
  have hh := native_late_cap_subpower_and_tail 2 ξ (by norm_num) hξ
  have hc := eventual_const_rpow_absorption (c:=4) (show ξ<2*ξ by linarith)
  filter_upwards [hh,hc,eventually_ge_atTop (1:ℕ)] with n hC hc hn
  dsimp only at hC ⊢
  let X := (n:ℝ)^ξ
  let B := nativeFIFOCap n ξ
  let C := nativeLateChildCap n 2
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hX : 1≤X := Real.one_le_rpow hn1 hξ.le
  have hB := Nat.ceil_lt_add_one (show 0≤X by linarith)
  change (B:ℝ)<X+1 at hB
  have hC' : (C:ℝ)≤X := hC.2.1
  refine ⟨hC.1,?_,?_,?_⟩
  · exact (show (B:ℝ)+2≤4*X by linarith).trans hc
  · exact (show (C:ℝ)+2≤4*X by linarith).trans hc
  · intro r p hr hr' hp hpR
    have h := (hC.2.2 r p hr hr' hp hpR).2
    rw [native_sqrt_power_to_population]
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))

#print axioms native_critical_log_debts
#print axioms native_critical_small_roster_and_cap
end
end JSP960.CriticalQuery.FixedSample
