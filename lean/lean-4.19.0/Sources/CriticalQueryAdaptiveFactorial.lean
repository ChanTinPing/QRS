module

public import CriticalQueryPredictableRareStop
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Sum
@[expose] public section

/-!
# Factorial moments of adaptive sparse arrivals without any independence
Conditional factorial budgets propagate by Vandermonde coefficients.
This directly counts the few neighbors of a fixed marked host vertex
seen before its own processing step. After that step its single genuine
child batch is paid separately.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset Finset.Nat
noncomputable section

def expCoeff (r : ℝ) (k : ℕ) : ℝ := r^k/(k.factorial:ℝ)

theorem expCoeff_nonneg (r : ℝ) (h : 0≤r) (k : ℕ) : 0≤expCoeff r k := by
  unfold expCoeff
  positivity

theorem expCoeff_add (r s : ℝ) (k : ℕ) :
    (∑ ij ∈ antidiagonal k, expCoeff r ij.1*expCoeff s ij.2) = expCoeff (r+s) k := by
  unfold expCoeff
  rw [(Commute.all r s).add_pow',sum_div]
  apply sum_congr rfl
  intro ij h
  have hk := mem_antidiagonal.mp h
  have hi : ij.1≤k := by omega
  have hEq : k-ij.1=ij.2 := by omega
  have hc : (k.choose ij.1:ℝ)*ij.1.factorial*ij.2.factorial=k.factorial := by
    exact_mod_cast (hEq ▸ Nat.choose_mul_factorial_mul_factorial hi)
  have h1 : (ij.1.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : (ij.2.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h3 : (k.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp only [nsmul_eq_mul]
  field_simp [h1,h2,h3]
  rw [← hc]
  ring

variable {X : Type*} [Fintype X]

def countArrivals (inc : List X→X→ℕ) : (n : ℕ)→List X→Path X n→ℕ
  | 0,_,_ => 0
  | n+1,h,w => inc h w.1+countArrivals inc n (w.1::h) w.2

def totalRate (r : ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0,_ => 0
  | n+1,j => r j+totalRate r n (j+1)

theorem totalRate_nonneg (r : ℕ→ℝ) (hr : ∀ j,0≤r j) (n j : ℕ) :
    0≤totalRate r n j := by
  induction n generalizing j with
  | zero => simp [totalRate]
  | succ n ih => exact add_nonneg (hr j) (ih (j+1))

theorem factorial_shift_le (P : FiniteLaw X) (f : X→ℕ) (r : ℝ) (m k : ℕ)
    (h : ∀ j≤k,pathMean P (fun x => ((f x).choose j:ℝ))≤expCoeff r j) :
    pathMean P (fun x => ((m+f x).choose k:ℝ)) ≤
      ∑ ij∈antidiagonal k, (m.choose ij.1:ℝ)*expCoeff r ij.2 := by
  have he (x : X) : ((m+f x).choose k:ℝ) =
      ∑ ij∈antidiagonal k, (m.choose ij.1:ℝ)*((f x).choose ij.2:ℝ) := by
    exact_mod_cast Nat.add_choose_eq m (f x) k
  unfold pathMean
  simp_rw [he,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro ij hij
  have h2 : ij.2≤k := by have hh := mem_antidiagonal.mp hij; omega
  calc
    _ = (m.choose ij.1:ℝ)*(∑ x,P.mass x*((f x).choose ij.2:ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h ij.2 h2) (by positivity)

/-- The true conditional law may vary arbitrarily with history, including
a stopped branch and prior positive events. A deterministic bound for the
next stage's factorial moments suffices; no thinning independence claim. -/
theorem adaptive_factorial_arrivals (K : List X→FiniteLaw X)
    (inc : List X→X→ℕ) (r : ℕ→ℝ) (hr : ∀ j,0≤r j) (m : ℕ)
    (hloc : ∀ h t i, i≤m →
      pathMean (K h) (fun x => ((inc h x).choose i:ℝ))≤expCoeff (r t) i)
    (n t : ℕ) (h : List X) (k : ℕ) (hk : k≤m) :
    pathMean (pathLaw K h n) (fun w => ((countArrivals inc n h w).choose k:ℝ))≤
      expCoeff (totalRate r n t) k := by
  induction n generalizing t h k with
  | zero =>
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right,totalRate,expCoeff,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
        pathMean,mul_one,(pathLaw K h 0).total,le_refl]
    | succ k => simp [totalRate,countArrivals,pathMean,pathLaw,nilLaw,expCoeff,Nat.choose_zero_succ]
  | succ n ih =>
    let R := totalRate r n (t+1)
    let pay := fun x : X => ∑ ij∈antidiagonal k, ((inc h x).choose ij.1:ℝ)*expCoeff R ij.2
    have hA :
        pathMean (pathLaw K h (n+1))
          (fun w => ((countArrivals inc (n+1) h w).choose k:ℝ)) ≤
        ∑ x, (K h).mass x*pay x := by
      unfold pathMean
      change (∑ w : X×Path X n,
        (K h).mass w.1*(pathLaw K (w.1::h) n).mass w.2*
          ((inc h w.1+countArrivals inc n (w.1::h) w.2).choose k:ℝ)) ≤ _
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro x _
      have hx := factorial_shift_le (pathLaw K (x::h) n) (countArrivals inc n (x::h))
        R (inc h x) k (fun j hj => ih (t+1) (x::h) j (hj.trans hk))
      unfold pathMean at hx
      simp only [mul_assoc,← mul_sum]
      exact mul_le_mul_of_nonneg_left hx ((K h).nonneg x)
    apply hA.trans
    unfold pay
    simp only [mul_sum,mul_assoc,← sum_mul]
    rw [sum_comm]
    have hsum :
        (∑ ij∈antidiagonal k, ∑ x, (K h).mass x*((inc h x).choose ij.1:ℝ)*expCoeff R ij.2) ≤
        ∑ ij∈antidiagonal k, expCoeff (r t) ij.1*expCoeff R ij.2 := by
      apply sum_le_sum
      intro ij hmem
      rw [← sum_mul]
      have h1 : ij.1≤m := by
        have hh := mem_antidiagonal.mp hmem
        omega
      exact mul_le_mul_of_nonneg_right (hloc h t ij.1 h1)
        (expCoeff_nonneg R (totalRate_nonneg r hr _ _) _)
    apply le_trans _ (hsum.trans_eq (expCoeff_add _ _ _))
    apply sum_congr rfl _ |>.le
    intro ij _
    apply sum_congr rfl
    intro x _
    ring

#print axioms expCoeff_add
#print axioms adaptive_factorial_arrivals
end
end JSP960.CriticalQuery.Predictable
