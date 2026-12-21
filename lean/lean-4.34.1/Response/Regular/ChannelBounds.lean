module

public import Response.Regular.ChannelScale
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {p : ℝ}

theorem bounds (g : FixedInput C (n+1) p) (h : 20 ≤ Fintype.card C)
    (s : 20*(n+1) < (Fintype.card C)^2)
    (a : (Fintype.card C:ℝ)*(1-(Fintype.card C:ℝ)*p) ≤ 1) :
    Bounds (Fintype.card C) (n+1) (rare p (Fintype.card C) n)
      (beta p (Fintype.card C) n) (beta p (Fintype.card C) n - gamma p (Fintype.card C) n) := by
  let k := (Fintype.card C:ℝ)
  have size : 20 ≤ k := by unfold k; exact_mod_cast h
  have pos : 0 < k := by linarith
  have p0 := (Low.limits g).1.le
  have u : 0 < 1-k*p := g.letter none
  have p1 : k*p ≤ 1 := by linarith
  obtain ⟨t₁,t₂⟩ := rare_bound g
  have sm := scale size p0 p1 a t₁ t₂
  refine ⟨size,?_,⟨t₁,sm.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))⟩,
    range size p0 p1 u.le a t₁ sm,width size p0 p1 u.le a t₁ sm rfl⟩
  rw [← mul_div_assoc,div_lt_iff₀ (by change 0 < k^2; positivity),one_mul,mul_comm]
  exact_mod_cast s

end Response.Regular.Channel
