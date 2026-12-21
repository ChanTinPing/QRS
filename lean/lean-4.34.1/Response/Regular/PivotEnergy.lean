module

public import Response.Regular.PivotStirling
public import Response.Regular.PivotFactorial
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

theorem orbit_sum (p : A → B) (f : B → ℝ) :
    (∑ a, f (p a)) = ∑ b, (histogram p b:ℝ) * f b := by
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv p) (fun a => f (p a)), Fintype.sum_sigma]
  refine sum_congr rfl fun b _ => ?_
  have h (x : {i // p i = b}) : p (Equiv.sigmaFiberEquiv p ⟨b,x⟩) = b := x.property
  simp only [h,sum_const,card_univ,nsmul_eq_mul,histogram]

theorem orbit_energy (p : A → B) (s : Function.Surjective p)
    (c : A → ℕ) (u : B → ℕ)
    (eq : ∀ a, histogram p (p a) * c a = 2*u (p a)) :
    (∑ a, energy (c a)) =
      ∑ b, (energy (2*u b) - 2 * u b * log (histogram p b)) := by
  have pos (b) : (0:ℝ) < histogram p b := by
    obtain ⟨a,h⟩ := s b
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty {i // p i = b} from ⟨a,h⟩)
  let f := fun b => energy (2*u b) - 2 * u b * log (histogram p b)
  have e (a) : energy (c a) = f (p a) / histogram p (p a) := by
    apply (eq_div_iff (pos _).ne').mpr
    have r : 2*(u (p a):ℝ) = histogram p (p a)*(c a:ℝ) := by exact_mod_cast (eq a).symm
    unfold f energy
    rw [Nat.cast_mul,Nat.cast_ofNat,r]
    by_cases h : c a = 0
    · simp [h]
    rw [log_mul (pos _).ne' (by positivity)]
    ring
  simp only [e]
  rw [orbit_sum p (fun b => f b / histogram p b)]
  exact sum_congr rfl fun b _ => mul_div_cancel₀ _ (pos b).ne'

theorem twice (n : ℕ) : energy (2*n) = 2*energy n + 2*n*log 2 := by
  by_cases e : n = 0
  · simp [e,energy]
  unfold energy
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
  ring

theorem action_identity (p : A → B) (s : Function.Surjective p)
    (c : A → ℕ) (u : B → ℕ) {m : ℕ} (size : ∑ b, u b = m)
    (eq : ∀ a, histogram p (p a) * c a = 2*u (p a)) :
    action (m*2) c = 2 * (action m u + ∑ b, u b * log (histogram p b)) := by
  unfold action
  rw [mul_comm m,orbit_energy p s c u eq]
  simp only [twice,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,
    ← Nat.cast_sum,size]
  simp only [mul_assoc,← mul_sum]
  ring

end Response.Regular.Pivot
