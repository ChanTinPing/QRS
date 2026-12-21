module

public import Response.SATSign.FiniteLists
public import Response.SATSign.SchurPolynomial
@[expose] public section

namespace Response.SATSign.Schur
open Finset

def datum (j k : ℕ) : ℚ := (-1)^(k+1) * ((j.choose (k+1):ℕ):ℚ)
def midAt (k : ℕ) : ℚ := zMid.getD k 0
def radAt (k : ℕ) : ℚ := zRad.getD k 0

theorem zMid_length : zMid.length=11 := by decide +kernel
theorem zRad_length : zRad.length=11 := by decide +kernel

theorem midExp_eq (j : ℕ) : midExp j = ∑ k : Fin 11, datum j k*midAt k := by
  unfold midExp pol
  rw [list_eq_range_getD zMid 11 zMid_length,dot_map_fin]
  rfl

theorem radExp_eq (j : ℕ) : radExp j = ∑ k : Fin 11, |datum j k| *radAt k := by
  unfold radExp pol
  rw [list_eq_range_getD zRad 11 zRad_length,List.map_map,dot_map_fin]
  rfl

theorem all_exp_range (j : Fin 12) :
    -32 ≤ midExp j ∧ 0≤radExp j ∧ midExp j+radExp j ≤ 31 := by
  have h := (List.all_eq_true.mp exponent_range_checked) j.val (List.mem_range.mpr j.isLt)
  change (decide (0≤radExp j) && decide (-32≤midExp j) &&
    decide (midExp j+radExp j≤31)) = true at h
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact ⟨h.1.2,h.1.1,h.2⟩

noncomputable def trueExponent (z : Fin 11 → ℝ) (j : Fin 12) : ℝ :=
  ∑ k : Fin 11, (datum j k : ℝ) * z k

theorem trueExponent_box (v : Fin 11 → ℝ)
    (hv : ∀ k, |v k| ≤ (radAt k:ℝ)) (j : Fin 12) :
    |trueExponent (fun k => (midAt k:ℝ)+v k) j - (midExp j:ℝ)| ≤ (radExp j:ℝ) := by
  simp only [trueExponent,midExp_eq,radExp_eq,sum_fin_cast,Rat.cast_mul,Rat.cast_abs,
    mul_add,sum_add_distrib,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv k) (abs_nonneg _)

private theorem bern_eq_fin (a : ℕ) (val : ℕ → ℤ) (shift : ℕ) :
    let c := fun j : Fin 12 => coeff a val shift j
    let w := fun j : Fin 12 => c j*(triple j).1
    let u := (∑ k : Fin 11, |∑ j : Fin 12, w j * datum j k| * radAt k) +
        ∑ j : Fin 12, |c j| *(triple j).2.1
    bern a val shift =
      ((∑ j,w j) - u + (∑ j,min (c j) 0*(triple j).2.2),
      (∑ j,w j) + u + (∑ j,max (c j) 0*(triple j).2.2)) := by
  dsimp [bern]
  simp only [List.zipWith_map,List.zipWith_self,range_map_sum_fin]
  have hS :
      (∑ i : Fin 11, |dot ((List.range 12).map fun j => (pol j).getD i 0)
        ((List.range 12).map fun j => coeff a val shift j * (triple j).1)| * zRad.getD i 0) =
      ∑ k : Fin 11, |∑ j : Fin 12, coeff a val shift j * (triple j).1 * datum j k| * radAt k := by
    apply sum_congr rfl
    intro k _
    rw [dot_map_fin]
    congr 2
    apply sum_congr rfl
    intro j _
    rw [show (pol j).getD k 0 = datum j k from range_map_getD k.isLt]
    ring
  rw [hS]
  apply Prod.ext <;> simp only [sub_add_eq_sub_sub,add_assoc]

/-- The checked rational interval bounds the *correlated* exponentials of the
same moment vector. In particular the uncertainty is not summed per power. -/
theorem bern_sound (a : ℕ) (val : ℕ → ℤ) (shift : ℕ)
    (v : Fin 11 → ℝ) (hv : ∀ k, |v k| ≤ (radAt k:ℝ)) :
    let z := fun k : Fin 11 => (midAt k:ℝ)+v k
    (bern a val shift).1 ≤
      (∑ j : Fin 12, (coeff a val shift j : ℝ) * Real.exp (trueExponent z j)) ∧
    (∑ j : Fin 12, (coeff a val shift j : ℝ) * Real.exp (trueExponent z j)) ≤
      (bern a val shift).2 := by
  let z := fun k : Fin 11 => (midAt k:ℝ)+v k
  let c := fun j : Fin 12 => (coeff a val shift j:ℝ)
  let l := fun j : Fin 12 => ((triple j).1:ℝ)
  let E := fun j : Fin 12 => ((triple j).2.1:ℝ)
  let R := fun j : Fin 12 => ((triple j).2.2:ℝ)
  have hh (j : Fin 12) := triple_sound j (all_exp_range j).1
    (all_exp_range j).2.1 (all_exp_range j).2.2 (trueExponent_box v hv j)
  choose eps rem hE hR he using hh
  have hExp (j : Fin 12) : Real.exp (trueExponent z j) =
      l j*(1+∑ k : Fin 11, (datum j k:ℝ)*v k)+eps j+rem j := by
    rw [he j]
    congr 2
    simp only [trueExponent,midExp_eq,sum_fin_cast,Rat.cast_mul,z,mul_add,sum_add_distrib]
    ring
  change (bern a val shift).1 ≤ ∑ j,c j*Real.exp (trueExponent z j) ∧
    (∑ j,c j*Real.exp (trueExponent z j)) ≤ (bern a val shift).2
  simp_rw [hExp]
  rw [bern_eq_fin]
  push_cast
  exact signed_affine_sum c l eps rem E R (fun (j : Fin 12) (k : Fin 11) => datum j k) v (fun (k : Fin 11) => radAt k) hv hE hR

end Response.SATSign.Schur
