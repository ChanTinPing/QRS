module

public import TrueFourCycleEffectiveRootSeparation
public import Mathlib.Data.Matrix.Basic
@[expose] public section

/-! Time-dependent link mixing before the signed ordered tail:
resolving a fixed number of steps gives entrywise 1/N mixing as
soon as the all-remainder product is that small. Row/column budgets
alone are used on the other factors. No simultaneous diagonalization
or symmetry of distinct time matrices is assumed. -/
namespace JSP960.TrueFourCycle
open scoped BigOperators Matrix
noncomputable section

variable {I T : Type*} [Fintype I]

def rowAbs (A : Matrix I I ℝ) (i : I) : ℝ := ∑ j, |A i j|
def columnAbs (A : Matrix I I ℝ) (j : I) : ℝ := ∑ i, |A i j|
def flatLinkMatrix : Matrix I I ℝ := fun _ _ => (Fintype.card I : ℝ)⁻¹

theorem abs_mul_entry_le_row (A B : Matrix I I ℝ) (i j : I) {b : ℝ}
    (hB : ∀ k, |B k j| ≤ b) :
    |(A*B) i j| ≤ rowAbs A i * b := by
  rw [Matrix.mul_apply,rowAbs,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun u _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB u) (abs_nonneg _)

theorem abs_mul_entry_le_column (A B : Matrix I I ℝ) (i j : I) {a : ℝ}
    (hA : ∀ k, |A i k| ≤ a) :
    |(A*B) i j| ≤ a * columnAbs B j := by
  rw [Matrix.mul_apply,columnAbs,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun u _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hA u) (abs_nonneg _)

theorem columnAbs_mul_le (A B : Matrix I I ℝ) (j : I) {a : ℝ}
    (hA : ∀ k, columnAbs A k ≤ a) :
    columnAbs (A*B) j ≤ a * columnAbs B j := by
  unfold columnAbs
  calc
    _ ≤ ∑ i, ∑ k, |A i k| * |B k j| := by
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.mul_apply]
      simpa only [abs_mul] using
        (Finset.abs_sum_le_sum_abs (fun k => A i k * B k j) Finset.univ)
    _ = ∑ k, (∑ i, |A i k|)*|B k j| := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ k, a * |B k j| := Finset.sum_le_sum
      (fun k _ => mul_le_mul_of_nonneg_right (hA k) (abs_nonneg _))
    _ = _ := by rw [Finset.mul_sum]

variable [DecidableEq I]

theorem columnAbs_listProduct_le (R : T → Matrix I I ℝ) (ls : List T) {L : ℝ}
    (hL : 1 ≤ L) (hR : ∀ t j, columnAbs (R t) j ≤ L) :
    ∀ j, columnAbs (ls.map R).prod j ≤ L^ls.length := by
  classical
  induction ls with
  | nil =>
    intro j
    simp [columnAbs,Matrix.one_apply,abs_ite]
  | cons t ls ih =>
    intro j
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    refine (columnAbs_mul_le _ _ _ (hR t)).trans ?_
    rw [mul_comm L]
    exact mul_le_mul_of_nonneg_right (ih j) (by linarith)

omit [DecidableEq I] in
theorem flat_mul_entry_le (A : Matrix I I ℝ) (i j : I) :
    |((flatLinkMatrix : Matrix I I ℝ)*A) i j| ≤
      (Fintype.card I : ℝ)⁻¹*columnAbs A j := by
  apply abs_mul_entry_le_column
  intro k
  unfold flatLinkMatrix
  rw [abs_of_nonneg (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹)]

theorem time_ordered_link_flat_telescoping
    (A R : T → Matrix I I ℝ) (ls : List T) {L : ℝ} (hL : 1 ≤ L)
    (hEq : ∀ t, A t = R t + flatLinkMatrix)
    (hA : ∀ t i, rowAbs (A t) i ≤ L)
    (hR : ∀ t j, columnAbs (R t) j ≤ L) :
    ∀ i j, |((ls.map A).prod-(ls.map R).prod) i j| ≤
      ((ls.length:ℝ)*L^ls.length)*(Fintype.card I : ℝ)⁻¹ := by
  classical
  let s : ℝ := (Fintype.card I : ℝ)⁻¹
  have hs : 0 ≤ s := by positivity
  have hL0 : 0 ≤ L := by linarith
  induction ls with
  | nil => simp
  | cons t ls ih =>
    intro i j
    let U := (ls.map A).prod
    let V := (ls.map R).prod
    let W := U-V
    have hAlg : A t*U - R t*V = A t*W + flatLinkMatrix*V := by
      have hE : A t - R t = (flatLinkMatrix : Matrix I I ℝ) := by rw [hEq]; abel
      rw [← hE]
      dsimp [W]
      noncomm_ring
    change |(A t*U-R t*V) i j| ≤ (((ls.length+1:ℕ):ℝ)*L^(ls.length+1))*s
    rw [hAlg,Matrix.add_apply]
    have h1 : |(A t*W) i j| ≤ rowAbs (A t) i*((ls.length:ℝ)*L^ls.length*s) :=
      abs_mul_entry_le_row _ _ i j (fun k => ih k j)
    have h2 := flat_mul_entry_le V i j
    have hV := columnAbs_listProduct_le R ls hL hR j
    change columnAbs V j ≤ L^ls.length at hV
    calc
      _ ≤ |(A t*W) i j| + |((flatLinkMatrix : Matrix I I ℝ)*V) i j| := abs_add_le _ _
      _ ≤ L*((ls.length:ℝ)*L^ls.length*s) + s*L^ls.length :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_right (hA t i) (by positivity)))
          (h2.trans (mul_le_mul_of_nonneg_left hV hs))
      _ ≤ L*((ls.length:ℝ)*L^ls.length*s) + s*(L^ls.length*L) :=
        add_le_add_left (mul_le_mul_of_nonneg_left
          (by simpa using mul_le_mul_of_nonneg_left hL (pow_nonneg hL0 ls.length)) hs) _
      _ = _ := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ,s]; ring

theorem time_ordered_link_entry_after_resolution
    (A R : T → Matrix I I ℝ) (ls : List T) {L δ : ℝ} (hL : 1 ≤ L)
    (hEq : ∀ t, A t = R t + flatLinkMatrix)
    (hA : ∀ t i, rowAbs (A t) i ≤ L)
    (hR : ∀ t j, columnAbs (R t) j ≤ L)
    (hResidual : ∀ i j, |(ls.map R).prod i j| ≤ δ) (i j : I) :
    |(ls.map A).prod i j| ≤ ((ls.length:ℝ)*L^ls.length)*(Fintype.card I : ℝ)⁻¹+δ := by
  have h := time_ordered_link_flat_telescoping A R ls hL hEq hA hR i j
  have ha : (ls.map A).prod i j = ((ls.map A).prod - (ls.map R).prod) i j +
      (ls.map R).prod i j := by simp
  rw [ha]
  exact (abs_add_le _ _).trans (add_le_add h (hResidual i j))

omit [DecidableEq I] in
theorem forced_repeat_trace_le (A B : Matrix I I ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hA : ∀ i, |A i i| ≤ a) (hB : ∀ i, |B i i| ≤ b) :
    (∑ i, |A i i * B i i|) ≤ (Fintype.card I : ℝ)*a*b := by
  calc
    _ ≤ ∑ _i : I, a*b := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hA i) (hB i) (abs_nonneg _) ha
    _ = _ := by simp [mul_assoc]

end
end JSP960.TrueFourCycle

