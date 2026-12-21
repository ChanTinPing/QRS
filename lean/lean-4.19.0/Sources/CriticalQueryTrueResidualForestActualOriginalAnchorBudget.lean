module

public import CriticalQueryTrueResidualForestActualOriginalAnchorRMSScale
public import CriticalQueryTrueResidualForestActualOriginalNativeHostCaps
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable JSP960.BookJointSurvival.Timeline
open scoped Topology Classical
noncomputable section

theorem native_original_anchor_row_budget_small :
    ∀ᶠ n : ℕ in atTop, ∀ (k D B K : ℕ) (d : ℝ),
      let R := √(n:ℝ)
      let N := (n:ℝ)
      let N₀ := N-((D:ℝ)+1)
      let t := R^(53/100:ℝ)
      (k:ℝ)≤2*R → (D:ℝ)≤2*R → (B:ℝ)≤R^(1/200:ℝ) → (K:ℝ)≤R^(21/50:ℝ) →
      0≤d → d≤2*R →
      let e := t+(K:ℝ)*((B:ℝ)+1)+(D:ℝ)*forestAnchorMomentBias N N₀ k D B K d
      0≤e ∧ e≤2*t ∧ (k:ℝ)/N₀≤4/R := by
  have hConst := eventual_const_rpow_absorption (c:=5600) (a:=(17/40:ℝ)/2) (b:=(53/100:ℝ)/2) (by norm_num)
  filter_upwards [hConst,eventually_ge_atTop (64:ℕ)] with n hConst hn
  intro k D B K d
  dsimp only
  intro hk hd hB hK hd0 hd'
  let R := √(n:ℝ)
  let N := (n:ℝ)
  let N₀ := N-((D:ℝ)+1)
  let t := R^(53/100:ℝ)
  let e := t+(K:ℝ)*((B:ℝ)+1)+(D:ℝ)*forestAnchorMomentBias N N₀ k D B K d
  have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
  have hR0 : 0<R := Real.sqrt_pos.mpr hn0
  have hN : R^2=N := Real.sq_sqrt hn0.le
  have hR8 : 8≤R := by
    have h := Real.sqrt_le_sqrt (show (64:ℝ)≤n by exact_mod_cast hn)
    simpa only [R,show √(64:ℝ)=8 by rw [show (64:ℝ)=8^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤8)]]
      using h
  have hR1 : 1≤R := by linarith only [hR8]
  obtain hRr := forest_original_row_center_scale R k D B K d 0 0 0 t hR8
    (Nat.cast_nonneg _) hk (Nat.cast_nonneg _) hd (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hd0 hd' (by positivity) le_rfl le_rfl
  simp only [zero_add,add_zero,zero_mul,zero_div] at hRr
  have he : e≤t+1400*(1+(B:ℝ)+(K:ℝ)*((B:ℝ)+1)) := by
    unfold e forestAnchorMomentBias N₀ N
    have hnR : R^2=(n:ℝ) := hN
    rw [hnR] at hRr
    simpa only [mul_zero,zero_div,add_zero] using hRr
  have hB' : (B:ℝ)+1≤2*R^(1/200:ℝ) := by
    have h1 := Real.one_le_rpow hR1 (show 0≤(1/200:ℝ) by norm_num)
    linarith only [h1,hB]
  have hK' : 1+(K:ℝ)≤2*R^(21/50:ℝ) := by
    have h1 := Real.one_le_rpow hR1 (show 0≤(21/50:ℝ) by norm_num)
    linarith only [h1,hK]
  have hLate : 1400*(1+(B:ℝ)+(K:ℝ)*((B:ℝ)+1))≤t := by
    have h := mul_le_mul hB' hK' (by positivity) (by positivity : 0≤2*R^(1/200:ℝ))
    have ht : 5600*R^(17/40:ℝ)≤t := by
      unfold R t
      rwa [native_sqrt_power_to_population,native_sqrt_power_to_population]
    have hE : (2*R^(1/200:ℝ))*(2*R^(21/50:ℝ))=4*R^(17/40:ℝ) := by
      rw [show (2*R^(1/200:ℝ))*(2*R^(21/50:ℝ))=4*(R^(1/200:ℝ)*R^(21/50:ℝ)) by ring,
        ←Real.rpow_add hR0]
      congr 2
      norm_num
    rw [hE] at h
    have hp := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤1400 by norm_num)
    nlinarith only [hp,ht]
  have hD0 : R^2/2≤N₀ := by
    unfold N₀
    rw [←hN]
    nlinarith only [hd,mul_le_mul_of_nonneg_right hR8 hR0.le,hR8]
  have hN₀ : 0<N₀ := (by positivity : 0<R^2/2).trans_le hD0
  have hN₁ : 0<N₀-(k:ℝ) := by
    change (k:ℝ)≤2*R at hk
    apply sub_pos.mpr
    calc
      (k:ℝ) ≤ 2*R := hk
      _ < 4*R := by linarith only [hR0]
      _ ≤ R^2/2 := by nlinarith only [mul_le_mul_of_nonneg_right hR8 hR0.le]
      _ ≤ N₀ := hD0
  refine ⟨?_,he.trans (by linarith only [hLate]),?_⟩
  · change 0≤e
    unfold e forestAnchorMomentBias
    positivity
  · change (k:ℝ)/N₀≤4/R
    exact ((div_le_div_of_nonneg_right hk hN₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hD0)).trans_eq (by field_simp; ring)

#print axioms native_original_anchor_row_budget_small
end
end JSP960.CriticalQuery.FixedSample


