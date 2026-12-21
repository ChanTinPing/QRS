module

public import Response.Regular.OrientedPairs
@[expose] public section

open Finset Real Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {Ω S V C : Type} [Fintype C] [LinearOrder C] [Fintype V] [DecidableEq V] {d : ℕ}

def namedReversal (G : Ω → Net S V) (T : Ω → V × Fin d ≃ S) (ω : Ω) (w : V × Fin d) :=
  (T ω).symm ((G ω).rev (T ω w))

def tapeClass (t : Finset Ω) (G : Ω → Net S V) (T : Ω → V × Fin d ≃ S)
    (m : Ω → S → Option C) (x : V → Fin d → Option C) :=
  t.filter fun ω => slotTape (G ω) (T ω) (m ω) = x

def TypicalTapes (t : Finset Ω) (μ : Ω → ℝ) (G : Ω → Net S V) (T : Ω → V × Fin d ≃ S)
    (m : Ω → S → Option C) (p J Q : ℝ) :=
  ∀ x, let u := tapeClass t G T m x
       (∑ ω ∈ u, μ ω) ≤ J * (∏ v, starLaw p (x v)) ∧
         ∃ c : V × Fin d → Option C × Option C,
          (∀ ω ∈ u, ∀ w, c w =
            (Function.uncurry x w,Function.uncurry x (namedReversal G T ω w))) ∧
          SwitchInvariant u μ (namedReversal G T) c ∧
          (∀ w, (c w).1 ≠ (c w).2 → exp 1 ≤ Q * colourSize c (c w))

theorem pair_tape_bound {t : Finset Ω} {μ : Ω → ℝ} {G : Ω → Net S V}
    {T : Ω → V × Fin d ≃ S} {m : Ω → S → Option C} {p J Q : ℝ}
    (nn : ∀ ω ∈ t, 0 ≤ μ ω) (hq : 0 ≤ Q)
    (typ : TypicalTapes t μ G T m p J Q) :
    PairTapeBound t μ G T m p J Q := by
  intro I _ x e inj diff
  let u := tapeClass t G T m x
  let r := namedReversal G T
  have tr (ω) (_ : ω ∈ u) : Function.Involutive (r ω) := by
    intro w
    simp [r,namedReversal,(G ω).turn _]
  obtain ⟨mass,c,ce,inv,floor⟩ := typ x
  have cost := oriented_pairs inv (fun ω hω => nn ω (mem_filter.mp hω).1) tr
    ce hq floor e inj diff
  refine le_trans ?_ (cost.trans (mul_le_mul_of_nonneg_right mass (pow_nonneg hq _)))
  unfold eventWeight tapeClass
  rw [sum_filter]
  refine sum_le_sum fun ω hω => ?_
  split
  next h =>
    rw [ite_eq_left h.1,ite_eq_left]
    intro i
    simp only [namedReversal,h.2 i,Equiv.symm_apply_apply]
  next =>
    split
    · split <;> first | exact nn ω hω | exact le_rfl
    · exact le_rfl

end Response.Regular
