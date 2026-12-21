module

public import Response.SATSign.FaceHighMobius
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)

theorem highRead_poly_price (P Q : Law) {f : UnitInterval→ℝ} (hf : Measurable f)
    (hp : ∀ᵐ u ∂P.toMeasure,|f u|≤1) (hq : ∀ᵐ u ∂Q.toMeasure,|f u|≤1)
    (hS : Summable (fun n:ℕ=>(realReadMoment P f (n+1)-realReadMoment Q f (n+1))^2/((n:ℝ)+1)))
    (N : ℕ) (C : ℕ→ℝ) :
    |(∫ u, (∑ j∈range (N+1),C j*(f u)^j) ∂P.toMeasure)-
      (∫ u, (∑ j∈range (N+1),C j*(f u)^j) ∂Q.toMeasure)|≤
      Real.sqrt (∑ j∈range (N+1),(j:ℝ)*(C j)^2)*Real.sqrt (realReadDist P Q f) := by
  let D (j : ℕ) := realReadMoment P f j-realReadMoment Q f j
  have hI (R : Law) (hy : ∀ᵐ u ∂R.toMeasure,|f u|≤1) (j : ℕ) :
      Integrable (fun u=>C j*(f u)^j) R.toMeasure := by
    apply (Integrable.of_bound ((hf.pow_const j).aestronglyMeasurable) 1 ?_).const_mul
    filter_upwards [hy] with u hu
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hu
  have he : (∫ u, (∑ j∈range (N+1),C j*(f u)^j) ∂P.toMeasure)-
      (∫ u, (∑ j∈range (N+1),C j*(f u)^j) ∂Q.toMeasure)=
      ∑ j∈range (N+1),C j*D j := by
    rw [integral_finsetSum _ (fun j _=>hI P hp j),integral_finsetSum _ (fun j _=>hI Q hq j)]
    simp only [integral_const_mul,← sum_sub_distrib,D,realReadMoment,mul_sub]
  have hz : D 0=0 := by simp [D,realReadMoment]
  rw [he,sum_range_succ',hz,mul_zero,add_zero]
  let A (n : ℕ) := C (n+1)*Real.sqrt ((n:ℝ)+1)
  let B (n : ℕ) := D (n+1)/Real.sqrt ((n:ℝ)+1)
  have hp (n : ℕ) : 0<Real.sqrt ((n:ℝ)+1) := by positivity
  have hAB (n : ℕ) : A n*B n=C (n+1)*D (n+1) := by
    unfold A B
    field_simp [(hp n).ne']
  have hA (n : ℕ) : |A n|^2=((n:ℝ)+1)*(C (n+1))^2 := by
    rw [sq_abs]
    unfold A
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hB (n : ℕ) : |B n|^2=D (n+1)^2/((n:ℝ)+1) := by
    rw [sq_abs]
    unfold B
    rw [div_pow,Real.sq_sqrt (by positivity)]
  have hT := hS.sum_le_tsum (range N) (fun n _=>div_nonneg (sq_nonneg _) (by positivity))
  calc
    _ = |∑ n∈range N,A n*B n| := by simp only [hAB]
    _ ≤ ∑ n∈range N, |A n| * |B n| := by
      simpa only [abs_mul] using abs_sum_le_sum_abs (fun n=>A n*B n) (range N)
    _ ≤ Real.sqrt (∑ n∈range N,|A n|^2)*Real.sqrt (∑ n∈range N,|B n|^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := by
      simp only [hA,hB]
      rw [Finset.sum_range_succ',Nat.cast_zero,zero_mul,add_zero]
      push_cast
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hT) (Real.sqrt_nonneg _)

noncomputable def armBin (u v : ℝ) (t n : ℕ) : ℝ :=
  (t.choose n:ℝ)*u^n*v^(t-n)

theorem armBin_sum {u v : ℝ} (h : u+v=1) (t : ℕ) :
    ∑ n∈range (t+1),armBin u v t n=1 := by
  have H := add_pow u v t
  rw [h,one_pow] at H
  simpa only [armBin,mul_comm _ ((t.choose _ : ℕ):ℝ),mul_assoc,mul_left_comm] using H.symm

theorem armBin_nonneg {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (t n : ℕ) : 0≤armBin u v t n := by
  unfold armBin
  positivity

theorem armBin_bound {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (h : u+v=1) (t n : ℕ) :
    armBin u v t n≤1 := by
  by_cases hn : n≤t
  · exact (single_le_sum (fun m _=>armBin_nonneg hu hv t m) (mem_range.mpr (Nat.lt_succ_of_le hn))).trans_eq (armBin_sum h t)
  · simp [armBin,Nat.choose_eq_zero_of_lt (lt_of_not_ge hn)]

theorem armBin_norm {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (h : u+v=1) (t : ℕ) :
    (∑ j∈range (t+1),(j:ℝ)*armBin u v t j^2)≤t := by
  calc
    _ ≤ ∑ j∈range (t+1),(t:ℝ)*armBin u v t j := by
      refine sum_le_sum fun j hj=>?_ 
      have hT : (j:ℝ)≤t := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
      have hB := armBin_nonneg hu hv t j
      have hC := armBin_bound hu hv h t j
      apply mul_le_mul hT _ (sq_nonneg _) (by positivity)
      rw [pow_two]
      exact mul_le_of_le_one_right hB hC 
    _ = _ := by rw [← mul_sum,armBin_sum h,mul_one]

theorem armBin_difference_norm {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (h : u+v=1) (t : ℕ) :
    (∑ j∈range (t+2),(j:ℝ)*(armBin u v t j-armBin u v (t+1) j)^2)≤(2*t+1:ℝ) := by
  have h₁ : ∑ j∈range (t+2),(j:ℝ)*(armBin u v t j)^2≤t := by
    rw [show t+2=(t+1)+1 by omega,sum_range_succ]
    simp only [armBin,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self t),Nat.cast_zero,zero_mul,zero_pow (by decide : 2≠0),mul_zero,add_zero]
    exact armBin_norm hu hv h t
  have h₂ := armBin_norm hu hv h (t+1)
  have hU : ∑ j∈range (t+2),(j:ℝ)*(armBin u v t j-armBin u v (t+1) j)^2≤
      (∑ j∈range (t+2),(j:ℝ)*(armBin u v t j)^2)+(∑ j∈range (t+2),(j:ℝ)*(armBin u v (t+1) j)^2) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _=>?_ 
    have h := mul_nonneg (armBin_nonneg hu hv t j) (armBin_nonneg hu hv (t+1) j)
    have hE : (armBin u v t j-armBin u v (t+1) j)^2≤
        (armBin u v t j)^2+(armBin u v (t+1) j)^2 := by nlinarith only [h]
    exact (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg j)).trans_eq (by ring)
  exact hU.trans (by push_cast at h₂; linarith only [h₁,h₂])

end Response.SATSign
