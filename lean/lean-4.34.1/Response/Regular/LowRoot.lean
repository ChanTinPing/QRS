module

public import Response.Regular.Boundary
public import Response.Regular.StarProfile
@[expose] public section

open Real
noncomputable section
namespace Response.Regular.Low

theorem from_root {k n : ℕ} {p : ℝ} (hk : 3 ≤ k)
    (w : warningRoot k (n+1) p) : FixedInput (Fin k) n p := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have a : (0:ℝ) < k := by linarith
  have b : (0:ℝ) < k-1 := by linarith
  obtain ⟨⟨l,u⟩,z,e,_⟩ := w
  unfold endpoint at l u
  rw [div_le_iff₀ a] at l
  rw [le_div_iff₀ a] at u
  have m : 3/5/((k:ℝ)-1) < 1 := (div_lt_iff₀ b).mpr (by linarith)
  have f : 0 < 2/5/((k:ℝ)-1) := by positivity
  have hp : 0 < p := by nlinarith
  have cap : k*p < 1 := by linarith
  have hl : p < 1 := by nlinarith
  refine ⟨by simpa using (show 2 ≤ k by omega),?_,?_,?_,?_⟩
  · intro i
    cases i
    · simpa only [plantedLetter,Fintype.card_fin] using sub_pos.mpr cap
    · exact hp
  · rw [Fintype.card_fin]
    unfold q
    nlinarith
  · rw [Fintype.card_fin]
    exact z
  · rw [Fintype.card_fin]
    exact (eq_div_iff z.ne').mp e

end Response.Regular.Low
