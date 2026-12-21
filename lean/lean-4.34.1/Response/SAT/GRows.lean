module

public import Response.SAT.GWeight
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Disk.Geo
open ER (Law)
variable {ρ P Q : Law} {d : ℝ} {i j : ℕ}

theorem moment_anti (P : Law) (hij : i ≤ j) :
    moment P j ≤ moment P i := by
  have hi (n : ℕ) : Integrable (fun x : Hit => x.val^n) P.toMeasure := compact_int (by fun_prop)
  exact integral_mono (hi j) (hi i) fun x =>
    pow_le_pow_of_le_one x.property.1 x.property.2 hij

theorem moment_nn (P : Law) (i : ℕ) : 0 ≤ moment P i :=
  integral_nonneg fun x => pow_nonneg x.property.1 _

theorem rows (hd : 0 ≤ d) (hd' : d ≤ 6.40018) (hp : Regular P) (hq : Regular Q)
    (hρ : Live ρ) (hr : Table ρ)
    (h : Close (hits (retain P)) (hits (retain Q)) 0.00000099)
    (hs : Close (hits (armPrior d Q)) (hits ρ) 0.000000083)
    (hc : ∀ i < 13, moment P (i+1) ≤ cap i) (i : ℕ) :
    2*d*max (moment P (i+1)) (moment P 13)*image (armPrior d P) i ≤
      0.9036*weight i := by
  let j := min i 12
  have hj : j < 13 := by unfold j; omega
  have hm : max (moment P (i+1)) (moment P 13) ≤ cap j :=
    (max_le (moment_anti P (by unfold j; omega : j+1 ≤ i+1))
      (moment_anti P (by omega : j+1 ≤ 13))).trans (hc _ hj)
  have he := (image_anti (ρ := armPrior d P) (hp.safe_arm d).1 (min_le_left i 12)).trans
    (certified hd hd' hp hq hρ hr h hs j)
  have hh : 0 ≤ max (moment P (i+1)) (moment P 13) :=
    (moment_nn P 13).trans (le_max_right _ _)
  apply (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ 2*d*max (moment P (i+1)) (moment P 13))).trans
  have hu : 0 ≤ (upper j:ℝ)/unit+0.000026 := add_nonneg
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hu)
    ((row_checked hj).trans (mul_le_mul_of_nonneg_left (floor i) (by norm_num)))
  exact mul_le_mul (by linarith) hm hh (by norm_num)
end Response.SAT.Disk.Geo
#print axioms Response.SAT.Disk.Geo.rows
