module

-- Source only. Fixed-start trim/repeat/chord/duplicate positive bills are polynomial in log.
public import TrueFourCycleAdjacentOpenExactLogSquareCut
public import TrueFourCycleAdjacentOpenRetainedKernelRow
public import TrueFourCycleAdjacentOpenShortStaticSameField
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset
open scoped BigOperators Topology Classical
noncomputable section

def adjacentOpenCommonShortBill (D U : ℝ) (L : ℕ) : ℝ :=
  ((L+1:ℕ):ℝ)*(2*(U+U+U*U))+(L:ℝ)*(2*U)+4*D⁻¹

def adjacentOpenCommonShortDebt (D U ε : ℝ) (L : ℕ) : ℝ :=
  40*(2*(L:ℝ)+1)*ε*adjacentOpenCommonShortBill D U L +
    adjacentOpenCommonShortBill D U L*(42*((L+1:ℕ):ℝ)^2)/D + 8/D

/-- No factor involving the final endpoint population appears. The only
short-row cost is polylogarithmic times the relative comparison and
one physical inverse-codegree payment. -/
theorem adjacent_open_common_short_debt_size {D U ε Y : ℝ}
    (hD : 1≤D) (hU : 0≤U) (hUY : U≤Y) (hY : 1≤Y) (hε : 0≤ε)
    (S : Finset ℕ) (hS : ∀ L∈S,(L:ℝ)≤Y^2) (hCard : (S.card:ℝ)≤2*Y^2) :
    (∑ L∈S,adjacentOpenCommonShortDebt D U ε L)≤
      6100*Y^10*(ε+D⁻¹) := by
  have hY₀ : 0≤Y := zero_le_one.trans hY
  have hY₂ : Y≤Y^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right hY₀ hY
  have hYY {a b : ℕ} (h : a≤b) : Y^a≤Y^b := pow_le_pow_right₀ hY h
  have hInv : D⁻¹≤1 := (inv_le_one₀ (zero_lt_one.trans_le hD)).2 hD
  have hi : 0≤D⁻¹ := inv_nonneg.mpr (zero_le_one.trans hD)
  have hU₂ : U*U≤Y^2 := by rw [pow_two]; exact mul_le_mul hUY hUY hU hY₀
  have hU3 : 2*(U+U+U*U)≤6*Y^2 := by linarith only [hUY,hY₂,hU₂]
  have hY4 : 1≤Y^4 := one_le_pow₀ hY
  have hY8 : 1≤Y^8 := one_le_pow₀ hY
  have hPoint (L : ℕ) (hL : L∈S) : adjacentOpenCommonShortDebt D U ε L≤
      3050*Y^8*(ε+D⁻¹) := by
    have hL₀ : 0≤(L:ℝ) := Nat.cast_nonneg _
    have hL₁ : ((L+1:ℕ):ℝ)≤2*Y^2 := by
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hS L hL,show 1≤Y^2 from one_le_pow₀ hY]
    have hL₂ : 2*(L:ℝ)+1≤3*Y^2 :=
      by linarith only [hS L hL,show 1≤Y^2 from one_le_pow₀ hY]
    have hC₀ : 0≤adjacentOpenCommonShortBill D U L := by
      unfold adjacentOpenCommonShortBill
      positivity
    have hC : adjacentOpenCommonShortBill D U L≤18*Y^4 := by
      have hA := (mul_le_mul hL₁ hU3 (by positivity) (show 0≤2*Y^2 by positivity)).trans_eq
        (show (2*Y^2)*(6*Y^2)=12*Y^4 by ring)
      have hB := (mul_le_mul (hS L hL) (show 2*U≤2*Y by linarith only [hUY])
        (by positivity) (sq_nonneg Y)).trans_eq (show Y^2*(2*Y)=2*Y^3 by ring)
      unfold adjacentOpenCommonShortBill
      linarith only [hA,hB,hYY (show (3:ℕ)≤4 by decide),hY4,hInv]
    have hW : ((L+1:ℕ):ℝ)^2≤4*Y^4 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hL₁ 2).trans_eq (by ring)
    have hFirst : 40*(2*(L:ℝ)+1)*ε*adjacentOpenCommonShortBill D U L≤2160*Y^6*ε := by
      have hF := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL₂ (by norm_num : (0:ℝ)≤40)) hε
      exact (mul_le_mul hF hC hC₀ (by positivity)).trans_eq (by ring)
    have hSecond : adjacentOpenCommonShortBill D U L*(42*((L+1:ℕ):ℝ)^2)/D≤3024*Y^8*D⁻¹ := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hC
        (mul_le_mul_of_nonneg_left hW (by norm_num))
        (by positivity) (by positivity : 0≤18*Y^4)) hi).trans_eq (by ring)
    have hF := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hYY (show (6:ℕ)≤8 by decide)) (by norm_num : (0:ℝ)≤2160)) hε)
    have hI := mul_le_mul_of_nonneg_right hY8 hi
    have hPort : 8/D≤8*(Y^8*D⁻¹) :=
      by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hI) (by norm_num)
    have hPos₀ : 0≤Y^8*ε := by positivity
    have hPos₁ : 0≤Y^8*D⁻¹ := by positivity
    unfold adjacentOpenCommonShortDebt
    nlinarith only [hFirst,hSecond,hF,hPos₀,hPos₁,hPort]
  calc
    _ ≤ ∑ L∈S,3050*Y^8*(ε+D⁻¹) := sum_le_sum hPoint
    _ = (S.card:ℝ)*(3050*Y^8*(ε+D⁻¹)) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (by ring)

#print axioms adjacent_open_common_short_debt_size
end
end JSP960.TrueFourCycle
