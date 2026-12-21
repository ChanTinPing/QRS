module

public import Response.SATSign.WarningGrid.Column01
public import Response.SATSign.WarningGrid.Column02
public import Response.SATSign.WarningGrid.Column03
public import Response.SATSign.WarningGrid.Column04
public import Response.SATSign.WarningGrid.Column05
public import Response.SATSign.WarningGrid.Column06
public import Response.SATSign.WarningGrid.Column07
public import Response.SATSign.WarningGrid.Column08
public import Response.SATSign.WarningGrid.Column09
public import Response.SATSign.WarningGrid.Column10
public import Response.SATSign.WarningGrid.Column11
public import Response.SATSign.WarningGrid.Column12
public import Response.SATSign.WarningGrid.Column13
public import Response.SATSign.WarningGrid.Column14
public import Response.SATSign.WarningGrid.Column15
public import Response.SATSign.WarningGrid.Column16
public import Response.SATSign.WarningGrid.Column17
public import Response.SATSign.WarningGrid.Column18
public import Response.SATSign.WarningGrid.Column19
public import Response.SATSign.WarningGrid.Column20
public import Response.SATSign.WarningGrid.Column21
public import Response.SATSign.WarningGrid.Column22
public import Response.SATSign.WarningGrid.Column23
public import Response.SATSign.WarningGrid.Column24
public import Response.SATSign.WarningGrid.Column25
@[expose] public section

namespace Response.SATSign.WarningGrid
open Response.SATModel.Field
open Response.ER (Law)


theorem integerRows : (List.range 25).all (fun t=>integerRowOK (t+1))=true := by
  apply List.all_eq_true.2
  intro i hi
  have hlt := List.mem_range.1 hi
  interval_cases i
  case «0» => exact integerRow01
  case «1» => exact integerRow02
  case «2» => exact integerRow03
  case «3» => exact integerRow04
  case «4» => exact integerRow05
  case «5» => exact integerRow06
  case «6» => exact integerRow07
  case «7» => exact integerRow08
  case «8» => exact integerRow09
  case «9» => exact integerRow10
  case «10» => exact integerRow11
  case «11» => exact integerRow12
  case «12» => exact integerRow13
  case «13» => exact integerRow14
  case «14» => exact integerRow15
  case «15» => exact integerRow16
  case «16» => exact integerRow17
  case «17» => exact integerRow18
  case «18» => exact integerRow19
  case «19» => exact integerRow20
  case «20» => exact integerRow21
  case «21» => exact integerRow22
  case «22» => exact integerRow23
  case «23» => exact integerRow24
  case «24» => exact integerRow25


private theorem row_scale_aux (h l p q : ℝ)
    (hh : p≤h/(10^16*(10^22)^2)) (hl : l/(10^16*(10^18)^2)≤q)
    (hr : h≤10^8*l+10^51) : p≤q+1/10^9 := by
  norm_num at hh hl hr ⊢
  linarith only [hh,hl,hr]


theorem old_warning_row_le (t : ℕ) (ht : 1≤t) (ht' : t≤25) :
    pairPrice t old≤highPriorCoefficient Mesh.surrogate Mesh.surrogate t+1/10^9 := by
  have hi := (pair_bounds (D:=certificateScale) (by norm_num [certificateScale]) old old_pos t).2
  have hl := (pair_bounds (D:=certificateScale) (by norm_num [certificateScale]) new new_pos t).1
  rw [old_mass] at hi
  rw [new_mass,← highPrice_mesh] at hl
  have hin : t-1∈List.range 25 := List.mem_range.2 (by omega)
  have hb := (List.all_eq_true.mp integerRows) (t-1) hin
  rw [show t-1+1=t by omega] at hb
  have hN : pairHi certificateScale t old ≤
      10^8 * pairLo certificateScale t new+10^51 := of_decide_eq_true hb
  have hR : (pairHi certificateScale t old:ℝ) ≤
      (10:ℝ)^8 * (pairLo certificateScale t new:ℝ)+(10:ℝ)^51 := by exact_mod_cast hN
  refine row_scale_aux _ _ _ _ ?_ ?_ hR
  · exact_mod_cast hi
  · exact_mod_cast hl

theorem old_warning_row_actual {d : ℝ} {P : Law} (he : Mesh.Accurate)
    (hd : d∈Rates) (hP : P∈Response.SATModel.Field.Box)
    {t : ℕ} (ht : 1≤t) (ht' : t≤25) :
    pairPrice t old-28/1000000≤
      highPriorCoefficient (Response.SAT.armPrior d P) (Response.SAT.armPrior d P) t := by
  have H := (abs_le.mp (highPriorCoefficient_uniformArm he hd hP ht ht')).1
  linarith only [H,old_warning_row_le t ht ht']

def rowScale : ℕ := 2^40
def kUnits (t : ℕ) : ℤ :=
  ((pairLo (2^64) t old*rowScale/((2^64)*10^44):ℕ):ℤ)-
    (((rowScale*28+10^6-1)/10^6:ℕ):ℤ)

theorem kUnits_le_actual {d : ℝ} {P : Law} (he : Mesh.Accurate)
    (hd : d∈Rates) (hP : P∈Response.SATModel.Field.Box)
    {t : ℕ} (ht : 1≤t) (ht' : t≤25) :
    (kUnits t:ℝ)/rowScale≤highPriorCoefficient (Response.SAT.armPrior d P) (Response.SAT.armPrior d P) t := by
  have H := old_warning_row_actual he hd hP ht ht'
  have L := (pair_bounds (D:=2^64) (by decide) old old_pos t).1
  rw [old_mass] at L
  have hD : 0<(rowScale:ℝ) := by unfold rowScale; norm_num
  have hL := (ratio_floor (n:=pairLo (2^64) t old*rowScale) (k:=2^64*10^44) (by decide)).1
  have hU := ratio_ceil (n:=rowScale*28) (k:=10^6) (by decide)
  unfold kUnits
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hL hU
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  have hA : ((pairLo (2^64) t old*rowScale/((2^64)*10^44):ℕ):ℝ)/rowScale≤pairPrice t old := by
    apply (div_le_iff₀ hD).2
    refine hL.trans ?_
    have hS := mul_le_mul_of_nonneg_right L hD.le
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hS ⊢
    nlinarith only [hS]
  have hB : (28:ℝ)/10^6≤((((rowScale*28+10^6-1)/10^6:ℕ):ℕ):ℝ)/rowScale := by
    apply (le_div_iff₀ hD).2
    convert hU using 1 <;> norm_num [rowScale] <;> rfl
  rw [sub_div]
  linarith only [H,hA,hB]

#print axioms kUnits_le_actual
#print axioms old_warning_row_actual

end Response.SATSign.WarningGrid
