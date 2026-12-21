module

public import ZigzagTopLipschitz
@[expose] public section

/-! The smooth largest residual class count varies by at most a linear
function of the change in the colour budget and the number of removed
classes. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Tilt
variable {n a b s : ℕ} {K L : ℝ}

def topCount (n a : ℕ) (K : ℝ) (s : ℕ) :=
  J K s * p a (yStar a (X n a s) (J K s)) (a-1)

theorem topProb_le (ha : 2 ≤ a) (y : ℝ) : p a y (a-1) ≤ 1 := by
  rw [← total ha y]
  exact single_le_sum (fun i _ => (p_pos ha y i).le) (mem_Ico.mpr ⟨by omega,by omega⟩)

theorem top_compare {x j u v : ℝ} (ha : 2 ≤ a) (hj : 0 < j)
    (hL : 0 < L) (hu : critical a x j u) (hv : critical a n L v)
    (hl : (n:ℝ) / L ≤ a) :
    |j * p a u (a-1) - L * p a v (a-1)| ≤ |x-n| + (a+1:ℝ)*|j-L| := by
  have hm : |p a u (a-1) - p a v (a-1)| ≤ |x/j - n/L| := by
    cases a with
    | zero => omega
    | succ b => exact top_lipschitz (by omega) hu hv
  have eq : j * (x/j-n/L) = (x-n) - (n/L)*(j-L) := by field_simp; ring
  have h1 := mul_le_mul_of_nonneg_left hm (abs_nonneg j)
  rw [← abs_mul, ← abs_mul, eq] at h1
  have h2 := abs_sub (x-n) ((n/L)*(j-L))
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/L)] at h2
  have h3 : |(j-L)*p a v (a-1)| ≤ |j-L| := by
    rw [abs_mul,abs_of_pos (p_pos ha _ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (topProb_le ha _)
  rw [show j * p a u (a-1) - L * p a v (a-1) =
    j*(p a u (a-1)-p a v (a-1)) + (j-L)*p a v (a-1) by ring]
  apply (abs_add_le _ _).trans
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right hl (abs_nonneg (j-L))]

theorem top_variation (hk : Bracket n a K) (hl : Bracket n a L) (hs : fits n a s) :
    |topCount n a K s - topCount n a L 0| ≤ (a+1:ℝ) * (|K-L|+2*s) := by
  have ha : 2 ≤ a := by have := hk.size; omega
  have h₀ := stationary hl (q:=0) (by simp)
  simp only [X,J,Nat.cast_zero,zero_mul,sub_zero] at h₀
  have hv := top_compare (n:=n) ha (hk.room (budget hs)).1 hl.pos
    (stationary hk (budget hs)) h₀
    ((div_le_iff₀ hl.pos).mpr (hl.high.trans (mul_le_mul_of_nonneg_right (by linarith) hl.pos.le)))
  have hx : |X n a s - n| = (s:ℝ)*a := by
    rw [X,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
  have hj : |J K s - L| ≤ |K-L| + s := by
    rw [J,sub_right_comm]
    simpa only [abs_of_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s)] using abs_sub (K-L) (s:ℝ)
  unfold topCount
  simp only [X,J,Nat.cast_zero,zero_mul,sub_zero] at hv ⊢
  apply hv.trans
  unfold X at hx
  unfold J at hj
  rw [hx]
  linarith only [mul_le_mul_of_nonneg_left hj (show 0 ≤ (a:ℝ)+1 by positivity),Nat.cast_nonneg (α:=ℝ) s]

#print axioms top_variation
end Response.Zigzag.Tilt
