module

public import Response.Regular.TapeSignals
@[expose] public section

open Finset Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {V C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

omit [Fintype C] [DecidableEq C] in
theorem option_same {p q : Option C} (h : ∀ a, p = some a ↔ q = some a) : p = q := by
  cases p with
  | some a => exact ((h a).mp rfl).symm
  | none =>
    cases q with
    | none => rfl
    | some a => exact (h a).mpr rfl

theorem valid_tape (G : Net (V × Fin (d+1)) V) (src : G.src = Prod.fst)
    (m : V × Fin (d+1) → Option C) (h : V → Option C) :
    G.Valid m h ↔ viable (inTape G m) ∧
      m = outTape (inTape G m) ∧ h = centreTape (inTape G m) := by
  have live : (∀ v, ∃ a, G.allowed m v a) ↔ viable (inTape G m) := by
    simp only [viable,viable_iff,tape_allowed G src]
  constructor
  · intro H
    have y := live.mp H.live
    refine ⟨y,?_,?_⟩
    · funext z
      rcases z with ⟨v,i⟩
      refine option_same fun a => ?_
      rw [H.send,outTape,signal_hard _ (valid_without _ _ (y v))]
      simp only [tape_other G src]
    · funext v
      refine option_same fun a => ?_
      rw [H.centre,centreTape,signal_hard _ (y v)]
      simp only [tape_allowed G src]
  · rintro ⟨y,e,t⟩
    refine ⟨live.mpr y,?_,?_⟩
    · intro v c
      rw [t,centreTape,signal_hard _ (y v)]
      simp only [tape_allowed G src]
    · rintro ⟨v,i⟩ c
      rw [congrFun e (v,i),outTape,signal_hard _ (valid_without _ _ (y v))]
      simp only [tape_other G src]

end Response.Regular
