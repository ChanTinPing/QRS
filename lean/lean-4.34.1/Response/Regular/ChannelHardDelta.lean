module

public import Response.Regular.ChannelRest
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

theorem unique (x : Fin n → Option C) (i : C)
    (h : absent (hardSet C) x = {some i}) : signal x = some i :=
  (signal_spec _ (by simp [h]) _).mpr h

theorem many (x : Fin n → Option C)
    (h : 2 ≤ (absent (hardSet C) x).card) : signal x = none :=
  (signal_spec _ (by omega) _).mpr h

theorem delta (v : Labels C → ℝ) (i j : C) (ne : i ≠ j) (b : Option C)
    (x : Fin n → Option C) (h : gives (oneTail b x) (some j)) :
    v (signal (oneTail (some i) x),b) - v (signal (oneTail none x),b) =
      if b = some i ∧ absent (hardSet C) x = {some j,some i} then hard v j i else 0 := by
  obtain ⟨nb,u|u⟩ := (gives_pair _ _ _).mp h
  · have t : absent (hardSet C) (oneTail (some i) x) = {some j} := by
      rw [erased,u,erase_eq_of_notMem (by simp [ne])]
    have m : absent (hardSet C) (oneTail none x) = {some j} := (absent_none _).trans u
    rw [unique _ _ t,unique _ _ m,sub_self,ite_eq_right]
    intro e
    have := e.2
    rw [u] at this
    have c := congrArg Finset.card this
    simp [Ne.symm ne] at c
  have z : signal (oneTail none x) = none :=
    many _ (by rw [absent_none,u]; simp [nb])
  rw [z]
  by_cases e : b = some i
  · subst b
    rw [unique _ j (by rw [erased,u,pair_comm,erase_insert (by simp [ne])]),ite_eq_left ⟨rfl,u⟩]
    rfl
  have t : signal (oneTail (some i) x) = none := many _ (by
    rw [erased,u,erase_eq_of_notMem (by simp [ne,Ne.symm e])]
    simp [nb])
  rw [t,sub_self,ite_eq_right (fun k => e k.1)]

end Response.Regular.Channel
