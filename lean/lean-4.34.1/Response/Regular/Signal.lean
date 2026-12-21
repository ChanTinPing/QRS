module

public import Response.Regular.HeadTable
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [DecidableEq C] [Fintype C] {d : ℕ}

def signal (x : Fin d → Option C) : Option C :=
  if h : (absent (hardSet C) x).card = 1 then
    (Finset.card_eq_one.mp h).choose else none

theorem signal_spec (x : Fin d → Option C)
    (v : 1 ≤ (absent (hardSet C) x).card) (a : Option C) :
    signal x = a ↔ gives x a := by
  unfold signal
  split
  next h =>
    let b := (Finset.card_eq_one.mp h).choose
    have e : absent (hardSet C) x = {b} := (Finset.card_eq_one.mp h).choose_spec
    have m : b ∈ hardSet C := (Finset.mem_sdiff.mp (show b ∈ absent (hardSet C) x by simp [e])).1
    change b = a ↔ _
    cases a with
    | none =>
      have ne : b ≠ none := by
        intro t
        rw [t] at m
        simp [hardSet] at m
      simp [ne,gives,h]
    | some c => simp [gives,e]
  next h =>
    cases a with
    | none => simp only [gives,true_iff]; omega
    | some c =>
      have l : absent (hardSet C) x ≠ {some c} := fun e => h (by simp [e])
      simp [gives,l]

def without (x : Fin (d+1) → Option C) (i : Fin (d+1)) :=
  fun j => x (i.succAbove j)

theorem unmarked (x : Fin (d+1) → Option C) (i : Fin (d+1)) :
    absent (hardSet C) x = (absent (hardSet C) (without x i)).erase (x i) := by
  ext b
  simp only [absent,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and,
    Finset.mem_erase,without]
  rw [Fin.exists_iff_succAbove i]
  simp only [not_or,ne_eq,eq_comm (a:=x i)]
  tauto

theorem valid_without (x : Fin (d+1) → Option C) (i : Fin (d+1))
    (v : 1 ≤ (absent (hardSet C) x).card) :
    1 ≤ (absent (hardSet C) (without x i)).card := by
  rw [unmarked x i] at v
  exact v.trans (Finset.card_le_card (Finset.erase_subset _ _))

theorem change_only (x : Fin (d+1) → Option C) (i : Fin (d+1))
    (v : 1 ≤ (absent (hardSet C) x).card) (e : signal (without x i) ≠ signal x) :
    signal x ≠ none ∧ signal (without x i) = none ∧ x i ≠ none ∧
      ∀ j, x j = x i → j = i := by
  let S := absent (hardSet C) (without x i)
  have eq : absent (hardSet C) x = S.erase (x i) := unmarked x i
  have mem : x i ∈ S := by
    by_contra h
    rw [Finset.erase_eq_of_notMem h] at eq
    apply e
    unfold signal
    simp only [eq,S]
  have b : 2 ≤ S.card := by
    rw [eq,Finset.card_erase_of_mem mem] at v
    omega
  have z : signal (without x i) = none :=
    (signal_spec _ (valid_without x i v) none).mpr b
  refine ⟨fun h => e (z.trans h.symm),z,?_,?_⟩
  · have m := (Finset.mem_sdiff.mp mem).1
    intro h
    rw [h] at m
    simp [hardSet] at m
  · intro j h
    by_contra n
    obtain ⟨k,l⟩ := Fin.exists_succAbove_eq n
    exact (Finset.mem_sdiff.mp mem).2 (Finset.mem_image.mpr
      ⟨k,Finset.mem_univ _,by unfold without; rw [l,h]⟩)

end Response.Regular
