module

public import Response.Overlap.DegreeTest
@[expose] public section
open Real Finset
noncomputable section
namespace Response.Overlap.Shift
variable {I : Type} [Fintype I] {x : I → ℝ} {k a : ℝ}

theorem raw (T d : ℝ) (h : Row k x) (hk : 0 < k) (ha : 0 < a) :
    rel k x - ∑ i, a*fee T d (x i/a) =
      log (k*a)+1 + ∑ i, x i*witness T a (x i) -
        ∑ i, a*adjust d (witness T a (x i)) := by
  rw [h.entropy hk,log_mul hk.ne' ha.ne']
  simp only [identity T d ha (h.nn _),sum_add_distrib,sum_sub_distrib]
  rw [← sum_mul,h.total]
  ring

theorem cap_entropy (h : Row k x) (hk : 0 < k) : rel k x ≤ log k := by
  rw [h.entropy hk]
  apply add_le_of_nonpos_right
  apply sum_nonpos
  intro i _
  have hl : x i ≤ 1 := (single_le_sum (f := x) (fun j _ => h.nn j) (mem_univ i)).trans h.total.le
  exact mul_nonpos_of_nonneg_of_nonpos (h.nn i) (log_nonpos (h.nn i) hl)
end Response.Overlap.Shift
