module

public import Response.Regular.StarDist
public import Response.Regular.ReversalLower
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular

structure FixedInput (C : Type) [Fintype C] (n : ℕ) (p : ℝ) : Prop where
  many : 2 ≤ Fintype.card C
  letter : ∀ c, 0 < plantedLetter C p c
  qpos : 0 < q p (Fintype.card C)
  norm : 0 < Z p (Fintype.card C) n
  equation : (1-Fintype.card C*p)*Z p (Fintype.card C) n = Y p (Fintype.card C) n

variable {C V E : Type} [Fintype C] [DecidableEq C] [Fintype V] [Fintype E]
    {n : ℕ} {p η : ℝ}

omit [DecidableEq C] in
theorem FixedInput.star_pos (g : FixedInput C n p) : 0 < Z p (Fintype.card C) (n+1) := by
  rw [valid_step g.equation]
  exact mul_pos g.qpos g.norm

def FixedInput.law (g : FixedInput C n p) := starDist g.letter g.star_pos

theorem FixedInput.induced (g : FixedInput C n p) (a : Option C × Option C) :
    (inducedLaw wordLabel g.law).w a = if allowed a.1 a.2 then
      plantedLetter C p a.1 * plantedLetter C p a.2 / q p (Fintype.card C) else 0 := by
  rw [FixedInput.law,induced_head,head_reversal g.equation g.norm,head_formula g.equation g.norm]

theorem FixedInput.reverse (g : FixedInput C n p) (a : Option C × Option C) :
    (inducedLaw wordLabel g.law).w a = (inducedLaw wordLabel g.law).w a.swap := by
  rw [FixedInput.law,induced_head,induced_head]
  exact head_reversal g.equation g.norm _ _

structure StarProfile (V E : Type) [Fintype V] [Fintype E] (g : FixedInput C n p) (η : ℝ) where
  t : StarWord C (n+1) → ℕ
  l : Probe.Law (StarWord C (n+1))
  typ : Typical V l t
  rel : ∀ x, g.law.w x ≤ exp η * l.w x ∧ l.w x ≤ exp η * g.law.w x
  joined : Typical (E × Bool) (inducedLaw wordLabel l) (joinedCounts wordLabel t)
  sym : ∀ a, (inducedLaw wordLabel l).w a.swap = (inducedLaw wordLabel l).w a
  half : ∃ u, Typical E (inducedLaw wordLabel l) u

theorem star_profile (g : FixedInput C n p) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ {V E : Type} [Fintype V] [Fintype E],
      Fintype.card V = N → (E × Bool ≃ V × Fin (n+1)) → Nonempty (StarProfile V E g η) := by
  filter_upwards [balanced_words wordLabel Prod.swap g.law g.reverse Prod.swap_swap
    _ (blank_positive g.many g.letter g.star_pos) (none,none) rfl (blank_label g.many) he]
    with N r
  intro V E _ _ size φ
  obtain ⟨t,l,h,e,q,s,k⟩ := r size φ
  exact ⟨⟨t,l,h,e,q,s,k⟩⟩

end Response.Regular
