module

public import CriticalQueryTrueResidualForestMessageLocal
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X I : Type*}

/-- Level sums preserve multiplicity of paths. This is useful even before
one has proved that an attached forest has no identifications. -/
def forestBranchLevel (child : I→Finset I) (f : I→X→ℝ) : ℕ→I→X→ℝ
  | 0, v, x => f v x
  | k+1, v, x => ∑ u ∈ child v,forestBranchLevel child f k u x

theorem forest_branch_level_abs (child : I→Finset I) (f : I→X→ℝ)
    (height : I→ℕ) (b : ℕ) (z : ℝ) (hz : 0≤z)
    (hheight : ∀ v u,u ∈ child v → height u<height v)
    (hb : ∀ v,(child v).card≤b)
    (v : I) (x : X) (k : ℕ)
    (hf : ∀ u,height u≤height v → |f u x|≤z) :
    |forestBranchLevel child f k v x| ≤ (b:ℝ)^k*z := by
  induction k generalizing v with
  | zero => simpa [forestBranchLevel] using hf v le_rfl
  | succ k ih =>
    unfold forestBranchLevel
    calc
      _ ≤ ∑ u ∈ child v, |forestBranchLevel child f k u x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ child v, (b:ℝ)^k*z := by
        apply sum_le_sum
        intro u hu
        exact ih u (fun a ha=>hf a (ha.trans (hheight v u hu).le))
      _ = ((child v).card:ℝ)*((b:ℝ)^k*z) := by simp
      _ ≤ (b:ℝ)*((b:ℝ)^k*z) := mul_le_mul_of_nonneg_right (by exact_mod_cast hb v) (by positivity)
      _ = _ := by rw [pow_succ']; ring

theorem forest_branch_levels_recurrence (H : Finset X) (Q : X→X→ℝ)
    (child : I→Finset I) (m e : I→X→ℝ)
    (hm : ∀ v x,m v x=e v x+forestKernelApply H Q
      (fun y=>∑ u ∈ child v,m u y) x)
    (k : ℕ) (v : I) (x : X) :
    forestBranchLevel child m k v x = forestBranchLevel child e k v x +
      forestKernelApply H Q (forestBranchLevel child m (k+1) v) x := by
  induction k generalizing v with
  | zero => exact hm v x
  | succ k ih =>
    let a := forestBranchLevel child m (k+1)
    change (∑ u ∈ child v, forestBranchLevel child m k u x) =
      (∑ u ∈ child v, forestBranchLevel child e k u x) +
        forestKernelApply H Q (fun y=>∑ u ∈ child v,a u y) x
    have he : (∑ u ∈ child v,forestKernelApply H Q (a u) x) =
        forestKernelApply H Q (fun y=>∑ u ∈ child v,a u y) x := by
      simp only [forestKernelApply,mul_sum]
      exact sum_comm
    rw [←he,←sum_add_distrib]
    exact sum_congr rfl (fun u hu=>ih u)

end
end JSP960.CriticalQuery.FixedSample
