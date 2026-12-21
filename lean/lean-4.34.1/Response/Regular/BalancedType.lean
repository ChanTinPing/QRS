module

public import Response.Regular.BalancedInteger
public import Response.ER.Empirical
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular
variable {X J : Type} [Fintype X] [Fintype J]

theorem balanced_type (A : J → X → ℤ) (p : X → ℝ)
    (nn : ∀ x, 0 ≤ p x) (unit : ∑ x, p x = 1)
    (bal : ∀ j, ∑ x, p x * A j x = 0)
    (z : X) (pos : 0 < p z) (blank : ∀ j, A j z = 0) {η : ℝ} (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∃ t : X → ℕ, ∃ l : Probe.Law X,
      (∀ x, (t x:ℝ) = N*l.w x) ∧ (∀ j, ∑ x, (t x:ℤ)*A j x = 0) ∧
      (∀ x, x ≠ z → Even (t x)) ∧
      ∀ x, p x ≤ exp η * l.w x ∧ l.w x ≤ exp η * p x := by
  obtain ⟨B,h⟩ := balanced_integer A p nn unit bal z pos blank
  have large : ∀ᶠ N : ℕ in atTop, ∀ x, 0 < p x →
      exp η * B ≤ N*((exp η-1)*p x) ∧ B ≤ N*((exp η-1)*p x) := by
    refine eventually_all.mpr fun x => ?_
    by_cases px : 0 < p x
    · have hpos := mul_pos (sub_pos.mpr (by simpa using exp_lt_exp.mpr he : 1 < exp η)) px
      have g := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hpos
      filter_upwards [g.eventually (eventually_ge_atTop (exp η * B)),
        g.eventually (eventually_ge_atTop B)] with n a b
      exact fun _ => ⟨a,b⟩
    exact Eventually.of_forall fun _ u => (px u).elim
  filter_upwards [large,eventually_ge_atTop 1] with N g hN
  obtain ⟨t,total,e,par,supp,close⟩ := h N
  have n : 0 < (N:ℝ) := by exact_mod_cast hN
  let l : Probe.Law X := ⟨fun x => t x / (N:ℝ),fun _ => by positivity,by
    rw [← sum_div,← Nat.cast_sum,total,div_self n.ne']⟩
  have typ (x) : (t x:ℝ) = N * l.w x := (mul_div_cancel₀ _ n.ne').symm
  refine ⟨t,l,typ,e,par,fun x => ?_⟩
  rcases (nn x).eq_or_lt with q|q
  · have a : l.w x = 0 := by simp [l,supp x q.symm]
    simp [a,← q]
  obtain ⟨f,b⟩ := g x q
  obtain ⟨lo,hi⟩ := abs_le.mp (close x)
  rw [typ] at lo hi
  constructor
  · exact le_of_mul_le_mul_left (by linarith only [f,mul_le_mul_of_nonneg_left lo (exp_pos η).le]) n
  · exact le_of_mul_le_mul_left (by linarith only [hi,b]) n

end Response.Regular
