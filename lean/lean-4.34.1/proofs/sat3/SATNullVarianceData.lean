module

public import SATNullInterval
@[expose] public section

/-! Integer variance price records and their checked polynomial signs. -/

namespace Response.SATSign
open Finset
open Response.ER (UnitInterval)

def nullVarianceScale : ℤ := 10^10

private def varianceRows : List (List ℤ) :=
  [[0,0,0,0,0,0,0,0,0,0,0,0,0,10000000000],
   [150073,-23062669,1058367529,-13651861692,70461058649,-137770228352,0,246955787437,0,-363312067733,0,372791445069,-176509588310,6123451759],
   [197145,-30293789,1389912248,-17914648321,92345621894,-180199934938,0,320852971955,0,-466733369566,0,473184056036,-222894512663,3673445394],
   [190216,-29225715,1340541799,-17261366190,88834658529,-172906316317,0,305224531150,0,-437567232230,0,436903036656,-204538817898,2152197801],
   [158883,-24407793,1119152757,-14392253230,73913024804,-143382297299,0,250247328807,0,-351855141425,0,344481551143,-160107116648,1227517054],
   [120266,-18471656,846564959,-10868158761,55656984192,-107481670099,0,184713325512,0,-252865773450,0,241283366080,-111266287043,679713178],
   [83618,-12839417,588051591,-7531547310,38418993433,-73727658003,0,123975254060,0,-163347126837,0,150746372596,-69109583731,365067408],
   [53397,-8195791,375023527,-4787067545,24283117579,-46181281156,0,75225136543,0,-93636696169,0,83109741229,-38379831615,190411838],
   [30932,-4744991,216831406,-2754361622,13858601954,-26008129338,0,40394993662,0,-46166084014,0,40332981078,-19870119067,98391854],
   [17010,-2607448,118947812,-1501535916,7476691902,-13796789163,0,20251220675,0,-21520833352,0,22399158876,-13424270396,50924239],
   [8835,-1354242,61779635,-779968533,3886078882,-7185952655,0,10822170540,0,-13795475006,0,22894886499,-15902173954,24445301]]

def nullVarianceUnits (t : Fin 11) (i : ℕ) : ℤ :=
  (varianceRows.getD t.val []).getD i 0+(if i=0 then 39990 else 0)

def nullVarianceMultiplier (t : Fin 11) : ℤ := (varianceRows.getD t.val []).getD 13 0

private def varianceResidual (t : Fin 11) (i : ℕ) : ℤ :=
  nullVarianceUnits t i+(if i=1 then nullVarianceMultiplier t else 0)-
    (if i=2 then nullVarianceMultiplier t else 0)-(if i=t.val+1 then nullVarianceScale else 0)+
    (if i=t.val+2 then nullVarianceScale else 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem varianceSignsChecked (t : Fin 11) :
    nullPolynomialCheck 12 (fun j => (nullVarianceUnits t j : ℚ)) 9 0 1 = true ∧
    nullPolynomialCheck 12 (fun j => (varianceResidual t j : ℚ)) 9 0 1 = true := by
  fin_cases t <;> constructor <;> decide +kernel

theorem nullVarianceMultiplier_nonneg (t : Fin 11) : 0 ≤ nullVarianceMultiplier t := by
  fin_cases t <;> decide +kernel

noncomputable def nullVariancePrice (t : Fin 11) (x : UnitInterval) : ℝ :=
  nullPolynomial 12 (fun j => (nullVarianceUnits t j : ℝ)) x.val / nullVarianceScale

noncomputable def nullVarianceSlope (t : Fin 11) : ℝ :=
  (nullVarianceMultiplier t : ℝ) / nullVarianceScale

theorem nullVariancePrice_continuous (t : Fin 11) : Continuous (nullVariancePrice t) := by
  unfold nullVariancePrice nullPolynomial
  fun_prop

private theorem sum_power_at (x : ℝ) {k : ℕ} (hk : k < 13) (c : ℤ) :
    (∑ j ∈ range 13, ((if j=k then c else 0 : ℤ) : ℝ)*x^j) = (c:ℝ)*x^k := by
  simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, sum_ite_eq', mem_range.mpr hk, ite_true]

private theorem varianceResidual_eval (t : Fin 11) (x : ℝ) :
    nullPolynomial 12 (fun j => (varianceResidual t j : ℝ)) x =
      nullPolynomial 12 (fun j => (nullVarianceUnits t j : ℝ)) x+
        (nullVarianceMultiplier t:ℝ)*x-(nullVarianceMultiplier t:ℝ)*x^2-
        (nullVarianceScale:ℝ)*x^(t.val+1)+(nullVarianceScale:ℝ)*x^(t.val+2) := by
  unfold nullPolynomial
  simp only [varianceResidual, Int.cast_add, Int.cast_sub, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  have ht := t.isLt
  rw [sum_power_at x (by omega : 1 < 13), sum_power_at x (by omega : 2 < 13),
    sum_power_at x (by omega : t.val+1 < 13), sum_power_at x (by omega : t.val+2 < 13), pow_one]

/-- Both tests in the rational certificate hold on the entire unit interval. -/
theorem nullVariancePrice_verified (t : Fin 11) (x : UnitInterval) :
    0 ≤ nullVariancePrice t x ∧
      (x.val^t.val-nullVarianceSlope t)*(x.val*(1-x.val)) ≤ nullVariancePrice t x := by
  have h0 : ((0:ℚ):ℝ) ≤ x.val := by simpa only [Rat.cast_zero] using x.property.1
  have h1 : x.val ≤ ((1:ℚ):ℝ) := by simpa only [Rat.cast_one] using x.property.2
  have hP := nullPolynomialCheck_sound 12 _ 9 (varianceSignsChecked t).1 h0 h1
  have hQ := nullPolynomialCheck_sound 12 _ 9 (varianceSignsChecked t).2 h0 h1
  simp only [Rat.cast_intCast] at hP hQ
  rw [varianceResidual_eval] at hQ
  have hS : 0 < (nullVarianceScale:ℝ) := by norm_num [nullVarianceScale]
  constructor
  · exact div_nonneg hP hS.le
  · unfold nullVariancePrice nullVarianceSlope
    apply (le_div_iff₀ hS).mpr
    rw [pow_succ x.val (t.val+1), pow_succ x.val t.val] at hQ
    have hZ : (nullVarianceMultiplier t:ℝ)/nullVarianceScale*(nullVarianceScale:ℝ) =
        (nullVarianceMultiplier t:ℝ) := div_mul_cancel₀ _ hS.ne'
    nlinarith only [hQ, congrArg (fun z : ℝ => z*(x.val*(1-x.val))) hZ]

end Response.SATSign
