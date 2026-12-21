module

public import Response.Regular.ChannelHardStep
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

theorem enough (x : Fin n → Option C) (y : Option C)
    (h : gives (oneTail y x) none) : 2 ≤ (absent (hardSet C) x).card := by
  rw [gives,erased] at h
  exact h.trans (card_le_card (erase_subset _ _))

theorem seen (x : Fin n → Option C) (i j : C)
    (h : 2 ≤ (absent (hardSet C) x).card) :
    signal (oneTail (some i) x) = some j ↔ j ≠ i ∧
      absent (hardSet C) x = {some j,some i} := by
  have t : 1 ≤ (absent (hardSet C) (oneTail (some i) x)).card := by
    rw [erased]
    by_cases q : some i ∈ absent (hardSet C) x
    · rw [card_erase_of_mem q]; omega
    rw [erase_eq_of_notMem q]; omega
  have ne : absent (hardSet C) x ≠ {some j} := by
    intro e
    rw [e,card_singleton] at h
    omega
  rw [signal_spec _ t,gives_pair]
  simp [ne]

theorem unchanged (v : Labels C → ℝ) (hv : ∀ i j, i ≠ j → hard v i j = 0)
    (x : Fin n → Option C) (i j : C) (h : gives (oneTail (some j) x) none) :
    v (signal (oneTail (some i) x),some j) = v (signal (oneTail none x),some j) := by
  have t := enough x _ h
  rw [many (oneTail none x) (by rwa [absent_none])]
  cases e : signal (oneTail (some i) x) with
  | none => rfl
  | some a =>
    apply sub_eq_zero.mp
    apply hv
    intro q
    subst a
    obtain ⟨ne,u⟩ := (seen x i j t).mp e
    rw [gives,erased,u,erase_insert (by simp [ne]),card_singleton] at h
    omega

end Response.Regular.Channel
