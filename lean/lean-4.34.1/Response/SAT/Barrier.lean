module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section
noncomputable section
namespace Response.SAT.Barrier

variable {ι : Type*} {D : ι → ι → ℝ} {B : ℝ}

/-- Mixing is required only on the family of trial vectors. -/
def Blends (D : ι → ι → ℝ) :=
  ∀ x y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ z, D z z =
    (1-t)^2*D x x + 2*t*(1-t)*D x y + t^2*D y y

theorem bounded (hb : 0 < B) (hd : ∀ x, |D x x| ≤ B) (hm : Blends D)
    (ht : ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧
      ∀ x, a ≤ D x x → ∃ y, D x x + c ≤ D x y) (x : ι) : D x x ≤ 0 := by
  by_contra! h
  obtain ⟨c,hc,hy⟩ := ht _ h
  let t := min (1/2 : ℝ) (c/(4*B))
  have hp : 0 < t := by unfold t; positivity
  have h₁ : t ≤ 1/2 := min_le_left _ _
  have h₂ : t*(4*B) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he (z : ι) (hz : D x x ≤ D z z) : ∃ w, D z z + t*c/2 ≤ D w w := by
    obtain ⟨y,hzy⟩ := hy _ hz
    obtain ⟨w,hw⟩ := hm z y t hp.le (by linarith)
    refine ⟨w,?_⟩
    have hu := (abs_le.mp (hd z)).2
    have hl := (abs_le.mp (hd y)).1
    have h₃ : t*(D z z-D y y) ≤ c/2 := by
      linarith only [mul_le_mul_of_nonneg_left (show D z z-D y y ≤ 2*B by linarith)
        hp.le,h₂]
    have h₄ : c ≤ 2*(1-t)*(D z y-D z z) := by
      exact (le_mul_of_one_le_left hc.le (by linarith : 1 ≤ 2*(1-t))).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    rw [hw]
    linarith only [mul_le_mul_of_nonneg_left h₃ hp.le,mul_le_mul_of_nonneg_left h₄ hp.le]
  have hi (n : ℕ) : ∃ z, D x x + n*(t*c/2) ≤ D z z := by
    induction n with
    | zero => exact ⟨x,by simp⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      obtain ⟨w,hw⟩ := he z ((le_add_of_nonneg_right (by positivity)).trans hz)
      exact ⟨w,by push_cast; linarith⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (B/(t*c/2))
  obtain ⟨z,hz⟩ := hi n
  linarith only [h,hz,(div_lt_iff₀ (by positivity)).mp hn,(abs_le.mp (hd z)).2]

end Response.SAT.Barrier
