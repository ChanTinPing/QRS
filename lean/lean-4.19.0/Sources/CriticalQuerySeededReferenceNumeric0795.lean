module

public import CriticalQuerySeededReferenceCanvasTV
public import CriticalQueryActualLateNativeCyclicJanossyWindow0795
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Topology Predictable Poissonization Reference
open scoped Classical Topology
noncomputable section

theorem seeded_reference_debt_calibrated (r T : ℕ) (q : ℝ) (hq : 0<q) (hr : 0<r) :
    let μ := (r:ℝ)*q
    seededReferenceOneDebt r T q μ=2*μ^2/(r:ℝ)+μ*(T:ℝ)^2/(r:ℝ)^2 := by
  dsimp only [seededReferenceOneDebt]
  field_simp [hq.ne',show (r:ℝ)≠0 from (Nat.cast_pos.mpr hr).ne']
  ring

set_option maxHeartbeats 1300000 in
theorem seeded_reference_0795_pointwise_debt (A ε : ℝ) (hA : 0<A) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀ (r : ℕ) (q : ℝ), 0<q →
      let μ := (r:ℝ)*q
      let T := nativePlantedHorizon0795 A R
      let W := ⌈2*R⌉₊
      R/2≤(r:ℝ) → (r:ℝ)≤2*R → μ<1 →
      0<T ∧ 2*T≤r ∧ r≤W+2 ∧
      ∀ s : ℕ,seededReferenceProductionDebt r s T W T q μ+(T:ℝ)^2*q≤
        ε+(s:ℝ)/((1-μ)*(T:ℝ)) := by
  let C := A+1
  have hC : 0<C := by unfold C; linarith
  have hRoom := native_eventual_power_domination (4*C) (41/100) 1 (by norm_num)
  have h1 := native_eventual_power_domination (32*C/ε^2) (-59/100) 0 (by norm_num)
  have h2 := native_eventual_power_domination (32*C^3/ε^2) (-77/100) 0 (by norm_num)
  have h3 := native_eventual_power_domination (2*C/ε) (-59/100) 0 (by norm_num)
  have h4 := native_eventual_power_domination (8*C^2/ε) (-18/100) 0 (by norm_num)
  filter_upwards [hRoom,h1,h2,h3,h4,eventually_ge_atTop (1:ℝ)] with R hRoom h1 h2 h3 h4 hR
  intro r q hq μ T W hrlo hrhi hμ
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hr : 0<r := Nat.cast_pos.mp (show 0<(r:ℝ) by linarith)
  have hr0 : 0<(r:ℝ) := Nat.cast_pos.mpr hr
  have hμ0 : 0<μ := mul_pos hr0 hq
  have hTL : A*R^(41/100:ℝ)≤(T:ℝ) := Nat.le_ceil _
  have hT : (T:ℝ)≤C*R^(41/100:ℝ) := by
    have h:=Nat.ceil_lt_add_one (show 0≤A*R^(41/100:ℝ) from by positivity)
    change (T:ℝ)<_ at h
    unfold C
    nlinarith only [h,Real.one_le_rpow hR (show (0:ℝ)≤41/100 by norm_num)]
  have hT0 : 0<T := Nat.cast_pos.mp ((show 0<A*R^(41/100:ℝ) by positivity).trans_le hTL)
  have hW : 2*R≤(W:ℝ) := Nat.le_ceil _
  have hTT : 2*T≤r := by
    rw [Real.rpow_one] at hRoom
    have hLin : 2*(T:ℝ)≤(r:ℝ) := by nlinarith only [hRoom,hT,hrlo]
    exact_mod_cast hLin
  have hWr : r≤W+2 := by
    exact_mod_cast hrhi.trans (hW.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤2)))
  refine ⟨hT0,hTT,hWr,?_⟩
  intro s
  have hQc : q≤2/R := by
    apply (le_div_iff₀ hR0).mpr
    have hh := mul_le_mul_of_nonneg_right hrlo hq.le
    change (r:ℝ)*q<1 at hμ
    nlinarith only [hh,hμ]
  have hInv : 1/(r:ℝ)≤2/R := (one_div_le_one_div_of_le (by positivity) hrlo).trans_eq (by field_simp)
  have hDebt1 : 2*μ^2/(r:ℝ)≤4/R := by
    have hm : μ^2≤1 := by nlinarith only [mul_nonneg hμ0.le (sub_nonneg.mpr hμ.le)]
    calc
      _ ≤ 2/(r:ℝ) := div_le_div_of_nonneg_right (by linarith) hr0.le
      _ = 2*(1/(r:ℝ)) := by ring
      _ ≤ 2*(2/R) := mul_le_mul_of_nonneg_left hInv (by norm_num)
      _ = _ := by ring
  have hInv2 : 1/(r:ℝ)^2≤(2/R)^2 := by
    simpa only [div_pow,one_pow] using pow_le_pow_left₀ (by positivity) hInv 2
  have hDebt2 : μ*(T:ℝ)^2/(r:ℝ)^2≤(4*C^2)*R^(-118/100:ℝ) := by
    calc
      _ ≤ (T:ℝ)^2/(r:ℝ)^2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ.le (sq_nonneg (T:ℝ))
      _ = (T:ℝ)^2*(1/(r:ℝ)^2) := by ring
      _ ≤ (C*R^(41/100:ℝ))^2 * (2/R)^2 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hT 2) hInv2 (by positivity) (by positivity)
      _ = _ := by
        rw [mul_pow,div_pow,←Real.rpow_natCast (R^(41/100:ℝ)),←Real.rpow_mul hR0.le,
         ←Real.rpow_natCast R 2]
        push_cast
        rw [show (41/100:ℝ)*2=82/100 by norm_num]
        rw [show C^2*R^(82/100:ℝ)*((2:ℝ)^2/R^(2:ℝ)) =
          (4*C^2)*(R^(82/100:ℝ)/R^(2:ℝ)) by ring,←Real.rpow_sub hR0]
        norm_num
  have hProd : (T:ℝ)*seededReferenceOneDebt r T q μ≤
      4*C*R^(-59/100:ℝ)+4*C^3*R^(-77/100:ℝ) := by
    rw [seeded_reference_debt_calibrated r T q hq hr]
    refine (mul_le_mul hT (add_le_add hDebt1 hDebt2) (by positivity) (by positivity)).trans_eq ?_
    rw [show (4:ℝ)/R=4*R^(-1:ℝ) by rw [Real.rpow_neg_one]; ring]
    calc
      _ = (4*C)*(R^(41/100:ℝ)*R^(-1:ℝ))+
          (4*C^3)*(R^(41/100:ℝ)*R^(-118/100:ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_add hR0,←Real.rpow_add hR0]; norm_num
  have hSmall₁ : 4*C*R^(-59/100:ℝ)≤ε^2/8 := by
    rw [Real.rpow_zero,div_mul_eq_mul_div] at h1
    have hh := (div_le_iff₀ (sq_pos_of_pos hε)).mp h1
    nlinarith only [hh]
  have hSmall₂ : 4*C^3*R^(-77/100:ℝ)≤ε^2/8 := by
    rw [Real.rpow_zero,div_mul_eq_mul_div] at h2
    have hh := (div_le_iff₀ (sq_pos_of_pos hε)).mp h2
    nlinarith only [hh]
  have hSqrt : Real.sqrt ((T:ℝ)*seededReferenceOneDebt r T q μ)≤ε/2 := by
    have hh : (T:ℝ)*seededReferenceOneDebt r T q μ≤(ε/2)^2 := hProd.trans (by linarith only [hSmall₁,hSmall₂])
    exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (by positivity))
  have hOver : (T:ℝ)*(μ/((W:ℝ)+2))≤(C/2)*R^(-59/100:ℝ) := by
    have hq' : μ/((W:ℝ)+2)≤1/(2*R) := by
      refine (div_le_div_of_nonneg_right hμ.le (by positivity)).trans ?_
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    refine (mul_le_mul hT hq' (by positivity) (by positivity)).trans_eq ?_
    rw [show C*R^(41/100:ℝ)*(1/(2*R)) = (C/2)*(R^(41/100:ℝ)*R^(-1:ℝ)) by
      rw [Real.rpow_neg_one]; field_simp,←Real.rpow_add hR0]
    norm_num
  have hExtras : (T:ℝ)^2*q≤2*C^2*R^(-18/100:ℝ) := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hT 2) hQc hq.le (by positivity)).trans_eq ?_
    rw [mul_pow,←Real.rpow_natCast (R^(41/100:ℝ)),←Real.rpow_mul hR0.le]
    push_cast
    rw [show (41/100:ℝ)*2=82/100 by norm_num,show (2:ℝ)/R=2*R^(-1:ℝ) by rw [Real.rpow_neg_one]; ring]
    rw [show C^2*R^(82/100:ℝ)*(2*R^(-1:ℝ)) = 2*C^2*(R^(82/100:ℝ)*R^(-1:ℝ)) by ring,←Real.rpow_add hR0]
    norm_num
  have hS3 : (C/2)*R^(-59/100:ℝ)≤ε/4 := by
    rw [Real.rpow_zero,div_mul_eq_mul_div] at h3
    have hh := (div_le_iff₀ hε).mp h3
    nlinarith only [hh]
  have hS4 : 2*C^2*R^(-18/100:ℝ)≤ε/4 := by
    rw [Real.rpow_zero,div_mul_eq_mul_div] at h4
    have hh := (div_le_iff₀ hε).mp h4
    nlinarith only [hh]
  unfold seededReferenceProductionDebt
  linarith only [hSqrt,hOver,hExtras,hS3,hS4]

#print axioms seeded_reference_0795_pointwise_debt
end
end JSP960.CriticalQuery.FixedSample
