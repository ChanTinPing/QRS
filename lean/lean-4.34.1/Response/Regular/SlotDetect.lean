module

public import Response.Regular.SlotRead
@[expose] public section

open Real Finset Matrix
noncomputable section
namespace Response.Regular.Slot.Read
variable {C : Type} [Fintype C] [LinearOrder C] {v w : Labels C → ℝ} (o : C)

theorem mono {a b : ℕ} (h : vanish o v a) (e : b ≤ a) : vanish o v b :=
  fun i hi => h i (hi.trans_le e)

theorem soft_zero (h : vanish o v 2) (i : C) : soft v i = 0 :=
  uniform o _ (fun j => h (some j,none) (by simp [level])) i

theorem base_zero (h : vanish o v 3) (i : C) : base v i = 0 :=
  uniform o _ (fun j => h (none,some j) (by simp [level])) i

theorem collapses (h : vanish o v 2) (i j : Option C) (ok : allowed i j) :
    v (i,j) = v (none,j) := by
  cases i with
  | none => rfl
  | some i =>
    cases j with
    | none => exact sub_eq_zero.mp (soft_zero o h i)
    | some j => exact sub_eq_zero.mp (hard_zero o (mono o h (by decide)) i j (by simpa [allowed,ne_comm] using ok))

theorem constant (h : vanish o v 3) (i j : Option C) (ok : allowed i j) :
    v (i,j) = v (none,none) := by
  rw [collapses o (mono o h (by decide)) i j ok]
  cases j with
  | none => rfl
  | some j => exact sub_eq_zero.mp (base_zero o h j)

theorem inject (v : Labels C → ℝ) (h : linear o v = 0) : v = 0 := by
  have t : vanish o v 3 := fun i _ => congrFun h i
  have z : v (none,none) = 0 := congrFun h (none,none)
  funext a
  obtain ⟨i,j⟩ := a
  by_cases e : allowed i j
  · exact (constant o t i j e).trans z
  obtain _|i := i
  · exact False.elim (e trivial)
  obtain _|j := j
  · exact False.elim (e (by simp [allowed]))
  have hij : j = i := by simpa [allowed] using e
  subst j
  have ht : eval o v (some i,some i) = 0 := congrFun h (some i,some i)
  simpa [eval] using ht

end Response.Regular.Slot.Read
