module

public import SATEnergyClockBudget
public import Response.SATModel.Boundary
public import Response.SATSign.SchurResponse
@[expose] public section

/-!
# North-II reuses the actual selected Poisson arm certificate

The fixed baseline already kernel-certified the true stopping rows
at the selected prior. No new interval/Fourier computation is needed.
This module matches the density and normalization used by the repair
argument; it handles the off-path compensation and the tail row.
The next step is binding the actual relay-row generating series to
these stopping rows, not assuming the graph clock inequality.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset MeasureTheory Response.ER Response.SATModel
open Response.SATSign Response.SATSign.Schur

abbrev avPrior := Boundary.prior
abbrev avDensity := Boundary.density

def northCavityRow (n : ℕ) : ℝ :=
  transverseRow (Response.SAT.armPrior Boundary.rate avPrior) n / 10000

theorem avDensity_lo : (alphaNumerators.lo:ℝ)/(alphaScale:ℝ) ≤ avDensity := by
  have h := Boundary.density_range.1
  unfold avDensity
  exact (by norm_num [alphaNumerators,alphaScale,Field.lower] :
    (alphaNumerators.lo:ℝ)/(alphaScale:ℝ) ≤ Field.lower).trans h.le

theorem avDensity_hi : avDensity ≤ (alphaNumerators.hi:ℝ)/(alphaScale:ℝ) := by
  have h := Boundary.density_range.2
  unfold avDensity
  exact h.le.trans (by norm_num [alphaNumerators,alphaScale,Field.upper])

theorem northWitness_eq_scaled (n : ℕ) : schurWitness n = (vInt n:ℝ)/10000 := by
  by_cases hn : n < 10
  · have he (k : Fin 10) : schurHead k = (vInt k.val:ℝ)/10000 := by
      fin_cases k <;> norm_num [schurHead,vInt,witness]
    rw [schurWitness,dite_eq_left hn]
    exact he ⟨n,hn⟩
  · rw [schurWitness,dite_eq_right hn,vInt,min_eq_right (by omega)]
    norm_num [schurHead,witness]

theorem northCavityRow_nn (n : ℕ) : 0 ≤ northCavityRow n :=
  div_nonneg (transverseRow_nonneg _ _) (by norm_num)

theorem actual_AV_northRow (n : ℕ) :
    (3*avDensity)*moment avPrior (n+1)*northCavityRow n ≤ (97/100:ℝ)*schurWitness n := by
  have h := transverseRow_checked avPrior Boundary.in_box.1 Boundary.regular Boundary.density_pos.le
    avDensity_lo avDensity_hi n
  have hn : 0 ≤ (vInt n:ℝ) := Int.cast_nonneg (vInt_pos n).le
  have hm := (div_le_iff₀ (Int.cast_pos.mpr (vInt_pos n))).mp h
  change 3*avDensity*moment avPrior (n+1)*
      transverseRow (Response.SAT.armPrior Boundary.rate avPrior) n ≤ _ at hm
  rw [northWitness_eq_scaled,northCavityRow,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num) hn)

theorem actual_AV_head_moment (i : Fin 10) : schurLower i ≤ moment avPrior (i.val+1) := by
  let j : Fin 11 := ⟨i.val,by omega⟩
  obtain ⟨hmem,hnum,_,_,_⟩ := boxData_checked j
  have hB := Boundary.in_box.1 (boundAt i.val) hmem
  change (boundAt i.val).2.Holds orbitScale (moment avPrior (boundAt i.val).1) at hB
  rw [show (boundAt i.val).1 = i.val+1 from hnum] at hB
  have ht : (0:ℝ) < (orbitScale:ℝ) := by exact_mod_cast (show 0 < orbitScale by decide)
  refine le_trans ?_ ((div_le_iff₀ ht).mpr (by simpa [mul_comm] using hB.1))
  fin_cases i <;> norm_num [schurLower,boundAt,orbitLimits,orbitRows,orbitScale,ceilDiv]

theorem actual_AV_moment10_hi :
    moment avPrior 10 ≤ ((boundAt 9).2.hi:ℝ)/(orbitScale:ℝ) := by
  obtain ⟨hmem,hnum,_,_,_⟩ := boxData_checked (9 : Fin 11)
  have hB := Boundary.in_box.1 (boundAt 9) hmem
  change (boundAt 9).2.Holds orbitScale (moment avPrior (boundAt 9).1) at hB
  rw [show (boundAt 9).1 = 10 from hnum] at hB
  have ht : (0:ℝ) < (orbitScale:ℝ) := by exact_mod_cast (show 0 < orbitScale by decide)
  exact (le_div_iff₀ ht).mpr (by simpa [mul_comm] using hB.2)

theorem actual_AV_tail_repriced (n : ℕ) (hn : 9 ≤ n) :
    (3*avDensity)*moment avPrior 10*northCavityRow n ≤ (97/100:ℝ)*schurHead 9 := by
  let Ahi := (alphaNumerators.hi:ℝ)/(alphaScale:ℝ)
  let Mhi := ((boundAt 9).2.hi:ℝ)/(orbitScale:ℝ)
  have hnu := transverseRow_le avPrior Boundary.in_box.1 Boundary.regular Boundary.density_pos.le
    avDensity_lo avDensity_hi n 9 hn
  have hk : northCavityRow n ≤ (tailUpper 9:ℝ)/10000 :=
    div_le_div_of_nonneg_right hnu (by norm_num)
  have ha : 0 ≤ Ahi := Boundary.density_pos.le.trans avDensity_hi
  have hm : (3*avDensity)*moment avPrior 10 ≤ 3*Ahi*Mhi :=
    mul_le_mul (mul_le_mul_of_nonneg_left avDensity_hi (by norm_num))
      actual_AV_moment10_hi (moment_mem _ _).1 (by positivity)
  have hM : 0 ≤ Mhi := (moment_mem _ _).1.trans actual_AV_moment10_hi
  refine (mul_le_mul hm hk (northCavityRow_nn n) (mul_nonneg (mul_nonneg (by norm_num) ha) hM)).trans ?_
  have hr : rowBound 10 ≤ (97/100:ℚ) := by
    have h := (List.all_eq_true.mp output_bound_checked) 9 (List.mem_range.mpr (by decide : 9 < 10))
    have hh : rowBound 10 ≤ (960524939881:ℚ)/10^12 := of_decide_eq_true h
    exact hh.trans (by norm_num)
  have ha' : (rowBound 10:ℝ) ≤ (97/100:ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hr
    push_cast at hc
    exact hc
  rw [rowBound_tail 9 (by decide)] at ha'
  push_cast at ha'
  have hv : (vInt 9:ℝ) = 360 := by norm_num [vInt,witness]
  rw [hv] at ha'
  have scaled := mul_le_mul_of_nonneg_right ha' (show 0 ≤ (360:ℝ)/10000 by norm_num)
  convert scaled using 1
  · unfold Ahi Mhi
    have hA : (alphaScale:ℝ) ≠ 0 := by norm_num [alphaScale]
    have hO : (orbitScale:ℝ) ≠ 0 := by norm_num [orbitScale]
    field_simp [hA,hO]
  · norm_num [schurHead]

theorem actual_AV_north_compensated (δ loss : ℕ → ℝ) (n : ℕ)
    (hδ : 0 ≤ δ n) (hL : δ n ≤ loss n)
    (hTail : 10 ≤ n → moment avPrior (n+1)+δ n ≤ moment avPrior 10) :
    (3*avDensity)*(moment avPrior (n+1)+δ n)*(northCavityRow n-loss n) ≤
      (97/100:ℝ)*schurWitness n := by
  have hd : (128/10:ℝ) ≤ 3*avDensity := by
    have hi := Boundary.density_range.1
    unfold avDensity Field.lower at *
    linarith
  have hp : 0 ≤ moment avPrior (n+1) := (moment_mem _ _).1
  have hf : 0 ≤ 3*avDensity := mul_nonneg (by norm_num) Boundary.density_pos.le
  by_cases hn : n < 10
  · let i : Fin 10 := ⟨n,hn⟩
    have hbound := actual_AV_northRow n
    have hrow : 3*avDensity*moment avPrior (i.val+1)*northCavityRow i.val ≤
        (97/100:ℝ)*schurHead i := by
      simpa only [schurWitness,hn,dite_true] using hbound
    have hR := schur_row_le_moment i hd (actual_AV_head_moment i) hrow
    exact (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (schur_compensated _ _ _ _ hp hR hδ hL) hf :
        (3*avDensity)*(moment avPrior (n+1)+δ n)*(northCavityRow n-loss n) ≤
          (3*avDensity)*moment avPrior (n+1)*northCavityRow n).trans hbound
  · have hn' : 10 ≤ n := le_of_not_gt hn
    have hs : northCavityRow n-loss n ≤ northCavityRow n := sub_le_self _ (hδ.trans hL)
    rw [mul_assoc,schurWitness,dite_eq_right hn]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (add_nonneg hp hδ)) hf).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hTail hn') (northCavityRow_nn n)) hf).trans ?_
    rw [← mul_assoc]
    exact actual_AV_tail_repriced n (by omega)

#print axioms actual_AV_northRow
#print axioms actual_AV_head_moment
#print axioms actual_AV_tail_repriced
#print axioms actual_AV_north_compensated
end Response.SATModel.EnergyBridge
