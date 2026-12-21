module

public import Response.Regular.StarSetCost
public import Response.Regular.MaskedBase
public import Response.Regular.ExpPinTail
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p z : ℝ}

def bareInput (p : ℝ) (T : Labels C → Labels C → ℝ) (a : Labels C) (z : ℝ) (b : Labels C) :=
  starInput p T a z b false false

theorem bare_law (hp : 0 < p) (hl : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (hq : q p (Fintype.card C) ≠ 0) (lo : 0 ≤ z) (hi : z ≤ 1)
    (T : Labels C → Labels C → ℝ) (nt : ∀ a b, 0 ≤ T a b) (a : Labels C)
    (norm : ∑ b, letterBase p a b * T a b = 1) :
    (∀ b, 0 ≤ bareInput p T a z b) ∧ ∑ b, bareInput p T a z b = 1 := by
  have e (b) : bareInput p T a z b =
      (1-z)*letterBase p a b + z*(letterBase p a b*T a b) := by
    simp only [bareInput,starInput,slotShift,mask,Bool.false_eq_true,↓reduceIte,Prod.mk.eta]
    ring
  simp_rw [e]
  constructor
  · intro b
    have h := (masked_base hp hl small a b false false).1
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hi) h) (mul_nonneg lo (mul_nonneg h (nt _ _)))
  · have u : ∑ b, letterBase p a b = 1 := tensor_unit (by linarith) hq _
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,u,norm]
    ring

theorem bare_avoid (T : Labels C → Labels C → ℝ) (a : Labels C)
    (np : ∀ b, 0 ≤ bareInput p T a z b) (I J : Finset (Option C)) :
    pinAvoid p T a z I J = avoidPair Prod.fst Prod.snd (bareInput p T a z) I J := by
  apply abs_of_nonneg
  exact Finset.sum_nonneg fun b _ => by split <;> [exact le_rfl; exact np b]

end Response.Regular
