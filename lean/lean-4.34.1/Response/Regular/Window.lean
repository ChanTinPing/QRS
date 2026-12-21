module

public import Response.Regular.Critical
@[expose] public section

open Real Filter
noncomputable section
namespace Response.Regular

/-- Uniform existence and strict sign in a window wider than the
exceptional-integer range. This does not assert the colourability law. -/
theorem window_sign (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 3 ≤ d →
      |(d:ℝ)-1-2*k*log k| ≤ C*log k →
      ∃! p : ℝ, p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧
        0 < Z p k (d-1) ∧ (1-k*p) = Y p k (d-1) / Z p k (d-1) ∧
        Z p k d ^ 2 ≠ q p k ^ d := by
  filter_upwards [window_unique C,eventually_ge_atTop 3] with k w hk
  intro d hd h
  have e : |((d-1:ℕ):ℝ)-2*k*log k| ≤ C*log k := by
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    exact h
  obtain ⟨p,⟨m,z,y⟩,u⟩ := w (d-1) e
  have pos : 0 < p := by
    have b : (3:ℝ) ≤ k := by exact_mod_cast hk
    apply lt_of_lt_of_le _ m.1
    unfold endpoint
    exact div_pos (sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (k:ℝ)-1)).mpr
      (by linarith))) (by linarith)
  refine ⟨p,⟨m,z,(eq_div_iff z.ne').mpr y,?_⟩,?_⟩
  · cases k with
    | zero => omega
    | succ k =>
      cases d with
      | zero => omega
      | succ d =>
        rw [Nat.cast_succ,Nat.succ_sub_one] at y
        exact strict_sign (by omega) (by omega) pos.ne' y
  · rintro x ⟨l,v,e',_⟩
    exact u x ⟨l,v,(eq_div_iff v.ne').mp e'⟩

end Response.Regular
