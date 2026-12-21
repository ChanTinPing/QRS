module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWIntensity
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter
open scoped Topology
noncomputable section

def referencePGWIntensity (x : ℝ) (L : ℕ) :=
  ∑ m∈range L, referenceCycleRate x (m+3)

set_option maxHeartbeats 400000 in
theorem reference_pgw_ratio_eventual (A ε : ℝ) (hA : 0≤A) (hε : 0<ε) :
    ∃ η>0, ∀ᶠ R : ℝ in atTop, ∀ (r s L : ℕ) (q μ : ℝ),
      let c := (r:ℝ)*q
      let δ := R^(-41/200:ℝ)
      R/2≤(r:ℝ) → (s:ℝ)≤A*R^(41/100:ℝ) → 0<q → 0≤μ →
      δ/128≤1-c → 1-c≤3*δ → δ/128≤1-μ → |μ-c|≤η*δ →
      referencePGWWeight r s μ (referencePGWIntensity μ L) ≤
        referencePGWBaseWeight s q c (referencePGWIntensity c L)*Real.exp ε := by
  let η := ε/(2*(6*A+64))
  have hη : 0<η := by unfold η; positivity
  refine ⟨η,hη,?_⟩
  have hRoom := native_eventual_power_domination (4*A) (41/100) 1 (by norm_num)
  have hHalf := native_eventual_power_domination 6 (-41/200) 0 (by norm_num)
  have hPair := native_eventual_power_domination (16*A^2/ε) (-9/50) 0 (by norm_num)
  filter_upwards [hRoom,hHalf,hPair,eventually_ge_atTop (1:ℝ)] with R hRoom hHalf hPair hR
  intro r s L q μ c δ hr hs hq hμ hc hC hM hD
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hc1 : c<1 := by linarith only [hc,hδ]
  have hμ1 : μ<1 := by linarith only [hM,hδ]
  have hHalf' : 6*δ≤1 := by simpa [δ] using hHalf
  have hc0 : (1:ℝ)/2≤c := by linarith only [hHalf',hC]
  have hRoom' : 4*(A*R^(41/100:ℝ))≤R := by simpa [mul_assoc] using hRoom
  have hS : (s:ℝ)<r := by nlinarith only [hRoom',hr,hs,hR]
  have hRS : 0<(r:ℝ)-s := sub_pos.mpr hS
  have hI := reference_cycle_intensity_diff c μ (1-δ/128) L
    (by linarith) hμ (by linarith) (by linarith) (by linarith)
  have hIE : |referencePGWIntensity c L-referencePGWIntensity μ L|≤64*η := by
    unfold referencePGWIntensity
    refine hI.trans ?_
    have hd : 0<2*(1-(1-δ/128)) := by linarith only [hδ]
    apply (div_le_iff₀ hd).mpr
    rw [abs_sub_comm]
    nlinarith only [hD]
  have hScale : R^(41/100:ℝ)*δ^2=1 := by
    rw [show δ^2=R^(-41/200:ℝ)*R^(-41/200:ℝ) by dsimp [δ]; ring,
      ←mul_assoc,←Real.rpow_add hR0,←Real.rpow_add hR0]
    norm_num
  have hUnit : 0≤|μ-c| *(1-c)/c := div_nonneg (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hc1.le)) (by linarith)
  have hAFirst : (s:ℝ)*(|μ-c| *(1-c)/c)≤6*A*η := by
    have hInner : |μ-c| *(1-c)/c≤6*η*δ^2 := by
      apply (div_le_iff₀ (show 0<c by linarith)).mpr
      have h := mul_le_mul hD hC (sub_nonneg.mpr hc1.le) (by positivity : 0≤η*δ)
      have hh := mul_le_mul_of_nonneg_right hc0 (show 0≤6*η*δ^2 by positivity)
      nlinarith only [h,hh]
    calc
      _ ≤ (A*R^(41/100:ℝ))*(6*η*δ^2) := mul_le_mul hs hInner hUnit (by positivity)
      _ = _ := by calc
        _ = (6*A*η)*(R^(41/100:ℝ)*δ^2) := by ring
        _ = _ := by rw [hScale,mul_one]
  have hASecond : (s:ℝ)*((μ/c)*(s:ℝ)/((r:ℝ)-s))≤ε/2 := by
    have hRatio : μ/c≤2 := (div_le_iff₀ (by linarith : 0<c)).mpr (by linarith)
    have hSub : R/4≤(r:ℝ)-s := by linarith only [hRoom',hr,hs]
    have hSq : (s:ℝ)^2≤(A*R^(41/100:ℝ))^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hs _
    have hIn : (s:ℝ)*((μ/c)*(s:ℝ)/((r:ℝ)-s)) ≤ 8*A^2*R^(-9/50:ℝ) := by
      calc
        _ = ((μ/c)*(s:ℝ)^2)/((r:ℝ)-s) := by ring
        _ ≤ (2*(A*R^(41/100:ℝ))^2)/(R/4) := by
          refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hSub).trans ?_
          exact div_le_div_of_nonneg_right
            (mul_le_mul hRatio hSq (by positivity) (by norm_num)) (by positivity)
        _ = _ := by
          rw [show (A*R^(41/100:ℝ))^2=A^2*R^(41/100:ℝ)*R^(41/100:ℝ) by ring]
          rw [show 2*(A^2*R^(41/100:ℝ)*R^(41/100:ℝ))/(R/4)=
             8*A^2*(R^(41/100:ℝ)*R^(41/100:ℝ)*R^(-1:ℝ)) by
              rw [Real.rpow_neg_one]; field_simp; ring]
          rw [←Real.rpow_add hR0,←Real.rpow_add hR0]
          norm_num
    have h := hPair
    rw [Real.rpow_zero] at h
    have hh := (div_le_iff₀ hε).mp (show (16*A^2*R^(-9/50:ℝ))/ε≤1 by
      simpa [div_mul_eq_mul_div] using h)
    exact hIn.trans (by linarith)
  have hE : (s:ℝ)*(|μ-c| *(1-c)/c + (μ/c)*(s:ℝ)/((r:ℝ)-s))+
    |referencePGWIntensity c L-referencePGWIntensity μ L|≤ε := by
    have hηE : (6*A+64)*η=ε/2 := by
      unfold η
      field_simp [show 6*A+64≠0 by positivity]; ring
    rw [mul_add]
    nlinarith only [hAFirst,hASecond,hIE,hηE]
  refine (reference_pgw_weight_ratio r s q μ (referencePGWIntensity c L) (referencePGWIntensity μ L) (by exact_mod_cast hS) hq hμ hc1.le).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE)
    (by unfold referencePGWBaseWeight; positivity)

#print axioms reference_pgw_ratio_eventual
end
end JSP960.CriticalQuery.FixedSample
