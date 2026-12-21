module

public import CriticalQueryActualLateNativeClosedComponents
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Filter JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

def nativeLateForestComponentCap (n : ℕ) : ℕ := ⌈(√(n:ℝ))^(21/50:ℝ)/4⌉₊

theorem native_late_forest_component_scalars :
    ∀ᶠ n : ℕ in atTop,
      let R := √(n:ℝ)
      let m := nativeLateForestComponentCap n
      let δ := R^(-41/200:ℝ)/128
      0<δ ∧ δ≤1 ∧ (3*m:ℕ)≤R^(21/50:ℝ) ∧
      (m:ℝ)*(3*R)≤δ*((n:ℝ)/2-1)/4 ∧
      R^(1/100:ℝ)/16777216≤δ^2/256*(m:ℝ) := by
  have hM := eventual_const_rpow_absorption (c:=12) (show (0:ℝ)<(21/50:ℝ)/2 by norm_num)
  have hSl := eventual_const_rpow_absorption (c:=4096) (a:=(71/50:ℝ)/2) (b:=(359/200:ℝ)/2) (by norm_num)
  filter_upwards [hM,hSl,eventually_ge_atTop (4:ℕ)] with n hM hSl hn
  dsimp only
  let R := √(n:ℝ)
  let m := nativeLateForestComponentCap n
  let δ := R^(-41/200:ℝ)/128
  have hn4 : (4:ℝ)≤n := by exact_mod_cast hn
  have hR0 : 0<R := Real.sqrt_pos.mpr (by linarith only [hn4])
  have hRn : R^2=(n:ℝ) := Real.sq_sqrt (by linarith only [hn4])
  have hR1 : 1≤R := by
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ)≤n by linarith only [hn4])
  have hPow : 12≤R^(21/50:ℝ) := by
    unfold R
    rw [native_sqrt_power_to_population]
    simpa only [Real.rpow_zero,mul_one] using hM
  have hMin : R^(21/50:ℝ)/4≤(m:ℝ) := Nat.le_ceil _
  have hMax : (m:ℝ)<R^(21/50:ℝ)/4+1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (((3*m):ℕ):ℝ)≤R^(21/50:ℝ) := by push_cast; linarith only [hMax,hPow]
  have hδ : 0<δ := by unfold δ; positivity
  have hδ1 : δ≤1 := by
    have hh : R^(-41/200:ℝ)≤R^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    rw [Real.rpow_zero] at hh
    unfold δ
    linarith only [hh]
  have hnSub : (n:ℝ)/4≤(n:ℝ)/2-1 := by linarith only [hn4]
  have hCost : (m:ℝ)*(3*R)≤δ*((n:ℝ)/2-1)/4 := by
    have hu : (m:ℝ)*(3*R)≤R^(71/50:ℝ) := by
      push_cast at h3
      calc
        _ = 3*(m:ℝ)*R := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right h3 hR0.le).trans_eq (by
          rw [show R^(21/50:ℝ)*R=R^(21/50:ℝ)*R^(1:ℝ) by rw [Real.rpow_one],←Real.rpow_add hR0]
          congr 1
          norm_num)
    have hv : 4096*R^(71/50:ℝ)≤R^(359/200:ℝ) := by
      unfold R
      rwa [native_sqrt_power_to_population,native_sqrt_power_to_population]
    have hw : R^(359/200:ℝ)/2048≤δ*((n:ℝ)/2-1)/4 := by
      have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnSub hδ.le) (by norm_num : (0:ℝ)≤4)
      refine (le_of_eq ?_).trans hh
      rw [←hRn]
      have he : R^(-41/200:ℝ)*R^2=R^(359/200:ℝ) := by
        rw [←Real.rpow_two,←Real.rpow_add hR0]
        congr 1
        norm_num
      unfold δ
      rw [show R^(-41/200:ℝ)/128*(R^2/4)/4=(R^(-41/200:ℝ)*R^2)/2048 by ring,he]
    have hQ : R^(71/50:ℝ)≤R^(359/200:ℝ)/2048 := by
      apply (le_div_iff₀ (by norm_num)).mpr
      nlinarith only [hv,Real.rpow_nonneg hR0.le (71/50)]
    exact hu.trans (hQ.trans hw)
  have hExp : R^(1/100:ℝ)/16777216≤δ^2/256*(m:ℝ) := by
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hMin (by positivity))
    unfold δ
    rw [div_pow,←Real.rpow_mul_natCast hR0.le]
    have hE : R^(-41/200*(2:ℕ):ℝ)*R^(21/50:ℝ)=R^(1/100:ℝ) := by
      rw [←Real.rpow_add hR0]; congr 1;norm_num
    calc
      _ = (R^(-41/200*(2:ℕ):ℝ)*R^(21/50:ℝ))/16777216 := by rw [hE]
      _ = _ := by ring
  exact ⟨hδ,hδ1,h3,hCost,hExp⟩

#print axioms native_late_forest_component_scalars
end
end JSP960.CriticalQuery.FixedSample
