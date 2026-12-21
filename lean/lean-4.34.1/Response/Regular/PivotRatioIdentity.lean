module

public import Response.Regular.PivotEnergy
public import Response.Regular.PivotCoefficient
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

theorem ratio_identity (p : A → B) (s : Function.Surjective p)
    (c : A → ℕ) (u : B → ℕ) {m : ℕ} (size : ∑ b, u b = m)
    (tot : ∑ a, c a = m*2)
    (eq : ∀ a, histogram p (p a) * c a = 2*u (p a)) :
    (m.factorial:ℝ) * (∏ a, ((c a).factorial:ℝ)) *
      (∏ b, (histogram p b:ℝ) ^ u b) /
    (((m*2).factorial:ℝ) * ∏ b, ((u b).factorial:ℝ)) =
      scale m u / scale (m*2) c * exp (-action (m*2) c / 2) := by
  have pos (b) : (0:ℝ) < histogram p b := by
    obtain ⟨a,h⟩ := s b
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty {i // p i = b} from ⟨a,h⟩)
  have f : (∏ b, (histogram p b:ℝ) ^ u b) =
      exp (∑ b, u b * log (histogram p b)) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun b _ => by rw [exp_natCast_mul,exp_log (pos _)]
  rw [f]
  calc
    _ = ((m.factorial:ℝ) / ∏ b, ((u b).factorial:ℝ)) /
        (((m*2).factorial:ℝ) / ∏ a, ((c a).factorial:ℝ)) *
        exp (∑ b, u b * log (histogram p b)) := by
      simp only [div_eq_mul_inv,mul_inv,inv_inv]
      ring
    _ = _ := by
      rw [stirling m u size,stirling _ c tot,mul_div_mul_comm,
        ← exp_sub,mul_assoc,← exp_add]
      congr 2
      linarith only [action_identity p s c u size eq]

end Response.Regular.Pivot
