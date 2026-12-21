module

public import Response.Regular.PivotAction
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

theorem orbit_prod (p : A → B) (f : B → ℝ) :
    (∏ a, f (p a)) = ∏ b, f b ^ histogram p b := by
  rw [← Equiv.prod_comp (Equiv.sigmaFiberEquiv p) (fun a => f (p a)), Fintype.prod_sigma]
  refine prod_congr rfl fun b _ => ?_
  have h (x : {i // p i = b}) : p (Equiv.sigmaFiberEquiv p ⟨b,x⟩) = b := x.property
  simp only [h,prod_const,card_univ,histogram]

def byClass (p : A → B) (u : B → ℕ) (b : B) :=
  if histogram p b = 1 then 2*u b else u b

def factor (p : A → B) (u : B → ℕ) (b : B) :=
  if histogram p b = 1 then correction (2*u b)/correction (u b) else correction (u b)

theorem port_factorization (p : A → B) (sz : ∀ b, histogram p b = 1 ∨ histogram p b = 2)
    (c : A → ℕ) (u : B → ℕ) (eq : ∀ a, histogram p (p a) * c a = 2*u (p a)) (m : ℕ) :
    scale m u / scale (m*2) c =
      correction m / correction (m*2) * ∏ b, factor p u b := by
  have e (a) : c a = byClass p u (p a) := by
    have g := eq a
    rcases sz (p a) with h|h <;> rw [h] at g <;> simp [byClass,h] <;> omega
  have w (b) : correction (byClass p u b) ^ histogram p b / correction (u b) =
      factor p u b := by
    rcases sz b with h|h
    · simp [byClass,factor,h]
    · simp [byClass,factor,h,sq,mul_div_cancel_right₀ _ (correction_pos _).ne']
  have f : (∏ a, correction (c a)) = ∏ b, correction (byClass p u b) ^ histogram p b := by
    simp only [e]
    exact orbit_prod p (fun b => correction (byClass p u b))
  simp only [scale,f,← w,prod_div_distrib]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem supported (p : A → B) (sz : ∀ b, histogram p b = 1 ∨ histogram p b = 2)
    (c : A → ℕ) (u : B → ℕ) (eq : ∀ a, histogram p (p a) * c a = 2*u (p a))
    (z : B) (one : histogram p z = 1) (S : Finset B)
    (two : ∀ b ∈ S, histogram p b = 2) (zero : ∀ b, b ≠ z → b ∉ S → u b = 0)
    (m : ℕ) :
    scale m u / scale (m*2) c =
      (correction (2*u z)/correction (u z)) / (correction (2*m)/correction m) *
      ∏ b ∈ S, correction (u b) := by
  have ne : z ∉ S := fun h => by have t := two z h; omega
  have t : (∏ b ∈ insert z S, factor p u b) = ∏ b, factor p u b := by
    refine prod_subset (subset_univ _) ?_
    intro b _ h
    obtain ⟨hb,f⟩ := not_or.mp (mt mem_insert.mpr h)
    simp [factor,zero b hb f,correction_zero]
  have w : (∏ b ∈ S, factor p u b) = ∏ b ∈ S, correction (u b) :=
    prod_congr rfl fun b hb => by simp [factor,two b hb]
  rw [port_factorization p sz c u eq,← t,prod_insert ne,w,factor,ite_eq_left one,
    mul_comm m]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

end Response.Regular.Pivot
