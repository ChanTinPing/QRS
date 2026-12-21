module

public import Response.Regular.TapeMass
@[expose] public section

open Finset Real Equiv Response.ER
open scoped Classical
noncomputable section
namespace Response.Regular
variable {E V C : Type} {d : ℕ} [Fintype C] [LinearOrder C] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype V]

def largeClasses (Q : ℝ) (x : StarTape V C (d+1)) :=
  ∀ w, (tapePort x w).1 ≠ (tapePort x w).2 →
    exp 1 ≤ Q * colourSize (tapePort x) (tapePort x w)

theorem planted_typical (φ : E × Bool ≃ V × Fin (d+1)) (A : Finset (StarTape V C (d+1)))
    {p Q δ : ℝ} (hl : ∀ c, 0 < plantedLetter C p c) (hq : 0 < q p (Fintype.card C))
    (hz : 0 < Z p (Fintype.card C) (d+1))
    (typ : ∀ x ∈ A, viable x ∧ upperPorts φ p δ x ∧ largeClasses Q x) :
    TypicalTapes (outcomes φ A) (fun _ => plantingMass E V C (d+1) p) (tapeNet φ)
      idSocket tapeOut p (tapeError E (Option C) δ) Q := by
  intro x
  by_cases hx : x ∈ A
  · obtain ⟨ok,cap,floor⟩ := typ x hx
    refine ⟨tape_mass φ A hx ok hl hq hz cap,tapePort x,?_,
      tape_switch_invariant φ A x (fun _ => plantingMass E V C (d+1) p),floor⟩
    intro ω hω w
    have g := ((tape_member φ A ω x).mp hω).2.2
    have e := (tape_reverse φ ω.1 x).mp g w
    exact Prod.ext rfl (congrArg Prod.fst e).symm
  · have empty : tapeClass (outcomes φ A) (tapeNet φ) idSocket tapeOut x = ∅ := by
      exact eq_empty_of_forall_notMem fun ω hω => hx (((tape_member φ A ω x).mp hω).2.1)
    dsimp only
    rw [empty,sum_empty]
    refine ⟨mul_nonneg (by unfold tapeError; positivity) (prod_nonneg ?_),
      fun _ => (none,none),by simp,?_,by simp⟩
    · intro v _
      refine div_nonneg ?_ hz.le
      split
      · exact prod_nonneg fun i _ => (hl _).le
      · exact le_rfl
    · intro a b _ P
      simp [eventWeight]

end Response.Regular
