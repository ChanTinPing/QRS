module

public import Response.Regular.MaskSize
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C]

def softRow (a : Labels C) : ℝ := if hardPair a then 0 else 1

def basicSize {C : Type*} (S : ℝ) (e : Labels C → ℝ) (a : Labels C) := √(S+e a)

theorem soft_weight {k : ℝ} {r : Labels C → ℝ} (n : ∀ a, 0 ≤ r a)
    (row : (∑ j, r (none,j)) ≤ 4/k)
    (col : (∑ i, r (i,none)) ≤ 4/k) :
    (∑ a, r a*softRow a) ≤ 8/k := by
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  have e (i : C) : (∑ j, r (some i,j)*softRow (some i,j)) = r (some i,none) := by
    simp [Fintype.sum_option,softRow,hardPair]
  simp_rw [e]
  rw [Fintype.sum_option] at col
  have h (j : Option C) : r (none,j)*softRow (none,j) = r (none,j) := by
    simp [softRow,hardPair]
  simp_rw [h]
  linarith only [row,col,n (none,none),show 8/k = 2*(4/k) by ring]

theorem basic_weights {k S D : ℝ} (w r e : Labels C → ℝ)
    (hp : 0 < k) (s : 0 ≤ S) (h : S ≤ 60000000*D) (d : 0 ≤ D)
    (n : ∀ a, 0 ≤ r a) (g : ∀ a, 0 ≤ e a) (w2 : ∑ a, w a ≤ 2)
    (soft : (∑ a, r a*softRow a) ≤ 8/k)
    (e1 : (∑ a, r a*e a) ≤ 2*D/k)
    (e2 : (∑ a, w a*e a) ≤ 6*D) :
    let V := basicSize S e
    (∑ a, w a*(V a)^2) ≤ 1000000000*D ∧
    (∑ a, r a*softRow a*(V a)^2) ≤ 1000000000*D/k := by
  intro V
  have v (a) : V a ^2 = S+e a := sq_sqrt (add_nonneg s (g a))
  have l : (∑ a, r a*softRow a*e a) ≤ 2*D/k := by
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) e1
    unfold softRow
    split
    · simp only [mul_zero,zero_mul]; exact mul_nonneg (n _) (g _)
    · rw [mul_one]
  simp_rw [v,mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,← Finset.sum_mul (f:=fun i => r i * softRow i)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right w2 s,h,e2,d]
  · apply le_of_mul_le_mul_right _ hp
    rw [le_div_iff₀ hp] at l soft
    rw [div_mul_cancel₀ _ hp.ne']
    linarith only [l,mul_le_mul_of_nonneg_right soft s,h,d]

end Response.Regular
